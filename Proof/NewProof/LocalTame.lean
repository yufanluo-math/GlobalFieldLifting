module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalPrimeToP
public import NewProof.MixedTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A tame group with only p-primary inertia. The lift below is built
at every height and then passed to the adic limit. -/
noncomputable section
namespace NewProof.Local
open Matrix Graded IsLocalRing Selmer
variable {G R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  {p q a : ℕ} {φ τ : G} {P : Subgroup G}

/-- Finite version of the usual presentation of the tame group with
inertia ℤₚ(1). P denotes the kernel of passage to that quotient. -/
structure PrimaryTame (P : Subgroup G) (φ τ : G) (p q : ℕ) : Prop where
  dense : (Subgroup.closure (insert φ (insert τ (P:Set G)))).topologicalClosure = ⊤
  relation : φ*τ*φ⁻¹/(τ^q) ∈ P
  primary : ∀ {E : Type} [Group E] [Finite E] (A : G →* E), IsLocallyConstant A →
    P ≤ A.ker → ∃ r : ℕ, A τ ^ (p^r) = 1
  realize : ∀ {E : Type} [Group E] [Finite E] (F T : E),
    (∃ r : ℕ, T^(p^r) = 1) → F*T*F⁻¹ = T^q →
    ∃ A : G →* E, IsLocallyConstant A ∧ P ≤ A.ker ∧ A φ = F ∧ A τ = T

theorem PrimaryTame.unique (u : PrimaryTame P φ τ p q) {E : Type} [Group E]
    (A B : G →* E) (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (hu : P ≤ A.ker) (hv : P ≤ B.ker) (he : A φ = B φ) (he' : A τ = B τ) : A = B := by
  let L : Subgroup G :=
    { carrier := {g | A g = B g}
      one_mem' := (map_one A).trans (map_one B).symm
      mul_mem' := by
        intro g h hg hh
        exact (map_mul A g h).trans ((congrArg₂ (· * ·) hg hh).trans (map_mul B g h).symm)
      inv_mem' := by
        intro g hg
        exact (map_inv A g).trans ((congrArg Inv.inv hg).trans (map_inv B g).symm) }
  have hle : Subgroup.closure (insert φ (insert τ (P:Set G))) ≤ L := by
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl|rfl|hg)
    · exact he
    · exact he'
    · exact (MonoidHom.mem_ker.mp (hu hg)).trans (MonoidHom.mem_ker.mp (hv hg)).symm
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  have hclosed : IsClosed (L : Set G) := isClosed_eq ha.continuous hb.continuous
  have hall := Subgroup.topologicalClosure_minimal _ hle hclosed
  rw [u.dense] at hall
  exact DFunLike.ext A B fun g => hall (Subgroup.mem_top g)

theorem PrimaryTame.rel (u : PrimaryTame P φ τ p q) {E : Type} [Group E]
    (A : G →* E) (hu : P ≤ A.ker) : A φ * A τ * (A φ)⁻¹ = A τ ^ q := by
  have h := MonoidHom.mem_ker.mp (hu u.relation)
  rwa [map_div,map_mul,map_mul,map_inv,map_pow,div_eq_one] at h

local notation "M" => maximalIdeal R

theorem reduce_primary {T : GL ι R} (hp : (p:R) ∈ M)
    (ht : ∃ r : ℕ, GeneralLinearGroup.map (residue R) T ^ (p^r) = 1)
    (n : ℕ) : ∃ r : ℕ, GeneralLinearGroup.map (proj M n) T ^ (p^r) = 1 := by
  obtain ⟨r,hr⟩ := ht
  rw [← map_pow] at hr
  have hT : T^(p^r) ∈ principal M 1 := by
    rw [mem_principal,← res_matrix_eq,map_one]; exact congrArg Units.val hr
  have ha : GeneralLinearGroup.map (proj M n) (T^(p^r)) ∈ principal (layerIdeal M n) 1 := by
    apply mem_principal.mpr
    change Deep _ 1 ((proj M n).mapMatrix (T^(p^r)).val-1)
    rw [← map_one (proj M n).mapMatrix,← map_sub]
    intro i j
    have h := mem_principal.mp hT i j
    rw [pow_one] at h ⊢
    exact Ideal.mem_map_of_mem _ h
  have hpn : (p:trunc M n) ∈ layerIdeal M n := by
    rw [← map_natCast (proj M n)]; exact Ideal.mem_map_of_mem _ hp
  obtain ⟨k,hk⟩ := Mixed.principal_exponent ha hpn (layer_nilpotent M n)
  refine ⟨r+k,?_⟩
  rwa [pow_add,pow_mul,← map_pow]

variable [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
  [∀ n, Finite (trunc (maximalIdeal R) n)] [Finite (ResidueField R)]

theorem PrimaryTame.integral (u : PrimaryTame P φ τ p q) (hi : IsAdic M)
    (hp : (p:R) ∈ M) (t : (ResidueField R)ˣ →* Rˣ)
    {A : G →* GL ι (ResidueField R)} (ha : IsLocallyConstant A) (hu : P ≤ A.ker)
    {F T : GL ι R} (hf : GeneralLinearGroup.map (residue R) F = A φ)
    (ht : GeneralLinearGroup.map (residue R) T = A τ)
    (hdf : GeneralLinearGroup.det F = t (GeneralLinearGroup.det (A φ)))
    (hdt : GeneralLinearGroup.det T = t (GeneralLinearGroup.det (A τ)))
    (hr : F*T*F⁻¹ = T^q) :
    ∃ U : G →* GL ι R, Continuous U ∧ P ≤ U.ker ∧ U φ = F ∧ U τ = T ∧
      ∀ g, GeneralLinearGroup.map (residue R) (U g) = A g ∧
        GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (A g)) := by
  let r := fun m => GeneralLinearGroup.map (n:=ι) (proj M m)
  have htp : ∃ d : ℕ, GeneralLinearGroup.map (residue R) T ^ (p^d) = 1 := by
    rw [ht]; exact u.primary A ha hu
  have hrel (m) : r m F * r m T * (r m F)⁻¹ = r m T ^ q := by
    rw [← map_inv,← map_mul,← map_mul,hr,map_pow]
  choose ρ hρ using fun m => u.realize (r m F) (r m T) (reduce_primary hp htp m) (hrel m)
  have hcomp {m n} (h : m ≤ n) (g) :
      GeneralLinearGroup.map (Ideal.Quotient.factorPow M h) (ρ n g) = ρ m g := by
    let f := GeneralLinearGroup.map (n:=ι) (Ideal.Quotient.factorPow M h)
    have he : f.comp (ρ n) = ρ m := by
      apply u.unique _ _ ((hρ n).1.comp f) (hρ m).1 _ (hρ m).2.1
      · rw [MonoidHom.comp_apply,(hρ n).2.2.1,(hρ m).2.2.1]; rfl
      · rw [MonoidHom.comp_apply,(hρ n).2.2.2,(hρ m).2.2.2]; rfl
      · intro x hx
        rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp ((hρ n).2.1 hx),map_one]
    exact DFunLike.congr_fun he g
  let U := adicRepresentation M ρ hcomp
  have hs (m g) : r m (U g) = ρ m g := adicRepresentation_reduce M ρ hcomp g m
  have hF : U φ = F := Mixed.unit_ext M (fun m => (hs m φ).trans (hρ m).2.2.1)
  have hT : U τ = T := Mixed.unit_ext M (fun m => (hs m τ).trans (hρ m).2.2.2)
  have hP : P ≤ U.ker := by
    intro g hg
    apply Mixed.unit_ext M
    intro m
    exact (hs m g).trans ((MonoidHom.mem_ker.mp ((hρ m).2.1 hg)).trans (map_one _).symm)
  let v := GeneralLinearGroup.map (n:=ι) (res M (show 1 ≤ 1 by decide))
  have hl : IsLocallyConstant (fun g => r 1 (U g)) := by
    rw [show (fun g => r 1 (U g)) = ρ 1 from funext (hs 1)]; exact (hρ 1).1
  have hred : (GeneralLinearGroup.map (residue R)).comp U = A := by
    apply u.unique _ _ (hl.comp v) ha _ hu
    · rw [MonoidHom.comp_apply,hF,hf]
    · rw [MonoidHom.comp_apply,hT,ht]
    · intro x hx
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hP hx),map_one]
  let d := t.comp (GeneralLinearGroup.det.comp A)
  have hd : IsLocallyConstant d := (ha.comp GeneralLinearGroup.det).comp t
  refine ⟨U,adicRepresentation_continuous M ρ hcomp hi (fun m => (hρ m).1),hP,hF,hT,
    fun g => ⟨DFunLike.congr_fun hred g,?_⟩⟩
  apply adicRepresentation_det M ρ hcomp d
  intro m
  let w := Units.map (proj M m).toMonoidHom
  have he : GeneralLinearGroup.det.comp (ρ m) = w.comp d := by
    apply u.unique _ _ ((hρ m).1.comp GeneralLinearGroup.det) (hd.comp w)
    · intro x hx
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp ((hρ m).2.1 hx),map_one]
    · intro x hx
      simp [d,MonoidHom.mem_ker.mp (hu hx)]
    · rw [MonoidHom.comp_apply,(hρ m).2.2.1,GeneralLinearGroup.map_det,hdf]; rfl
    · rw [MonoidHom.comp_apply,(hρ m).2.2.2,GeneralLinearGroup.map_det,hdt]; rfl
  exact DFunLike.congr_fun he g

end NewProof.Local
