module

public import NewProof.BootstrapShape
public import NewProof.MixedTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Specialization gives integral targets on the whole decomposition
group. Both the determinant and reduction are equalities of functions. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc
variable {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  {π : R} {h j p r : ℕ}
local notation "𝔪" => IsLocalRing.maximalIdeal R
local notation "κ" => IsLocalRing.ResidueField R

variable [Fact p.Prime] [Finite (IsLocalRing.ResidueField R)]
  [CharP (IsLocalRing.ResidueField R) p] {q : ℕ}

variable {H : Type} [Group H] [TopologicalSpace H]
  {A : H →* GL ι (trunc (IsLocalRing.maximalIdeal R) h)} {δ : H →* Rˣ}
  {U : H →* GL ι R}

open NewProof.Mixed

def Integral (A : H →* GL ι (trunc 𝔪 h)) (δ : H →* Rˣ) (U : H →* GL ι R) : Prop :=
  (∀ g, GeneralLinearGroup.map (proj 𝔪 h) (U g) = A g ∧ GeneralLinearGroup.det (U g) = δ g) ∧
  ∀ m : ℕ, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj 𝔪 m) (U g))

omit [Finite (IsLocalRing.ResidueField R)] in
theorem Integral.conj (hu : Integral A δ U) (C : GL ι R) :
    Integral ((MulAut.conj (GeneralLinearGroup.map (proj 𝔪 h) C)).toMonoidHom.comp A)
      δ ((MulAut.conj C).toMonoidHom.comp U) := by
  constructor
  · intro g
    change GeneralLinearGroup.map _ (C * U g * C⁻¹) = _ ∧ GeneralLinearGroup.det (C*U g*C⁻¹) = _
    rw [map_mul,map_mul,map_inv,(hu.1 g).1,map_mul,map_mul,map_inv,(hu.1 g).2]
    exact ⟨rfl,by simp [mul_comm,mul_assoc]⟩
  · intro m
    let C' := GeneralLinearGroup.map (proj 𝔪 m) C
    have e : (fun g => GeneralLinearGroup.map (proj 𝔪 m)
          (((MulAut.conj C).toMonoidHom.comp U) g)) =
        (fun M => C'*M*C'⁻¹) ∘ (fun g => GeneralLinearGroup.map (proj 𝔪 m) (U g)) := by
      funext g
      change GeneralLinearGroup.map _ (C*U g*C⁻¹) = _
      rw [map_mul,map_mul,map_inv]; rfl
    rw [e]
    exact (hu.2 m).comp _

omit [Finite (IsLocalRing.ResidueField R)] in
theorem pivot_integral (i : ι) (hc : IsLocallyConstant δ) :
    Integral ((GeneralLinearGroup.map (proj 𝔪 h)).comp ((pivotHom i).comp δ))
      δ ((pivotHom i).comp δ) :=
  ⟨fun _ => ⟨rfl,pivot_det _ _⟩,fun m => hc.comp (fun t =>
    GeneralLinearGroup.map (proj 𝔪 m) (pivot i t))⟩

variable [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [∀ m : ℕ, Finite (trunc (IsLocalRing.maximalIdeal R) m)]
  {φ τ : H} (B : Parameters R π p r h)

theorem Parameters.at_tame (T : Tame H φ τ q) (hpq : p.Coprime q)
    (f : ℤ_[p] →+* R) (hq : ∃ n, q = 1+p^r*n) (u : Shape Unit ι κ h)
    (θ : H →* Vec Unit (p^r)) (ct : IsLocallyConstant θ)
    (ht : T.W ≤ θ.ker) (tf : θ φ = 1) (tt : θ τ = u.value (p^r))
    (ca : IsLocallyConstant A) (pa : ∀ g, A g ∈ principal (layerIdeal 𝔪 h) 1)
    (fa : A φ = 1) (C : GL ι R)
    (ta : let V := GeneralLinearGroup.map (proj 𝔪 h) C
          A τ = V * B.put (u.inertia B.pos) * V⁻¹) :
    ∃ U, Integral A (B.char.comp θ) U := by
  rcases B.models f hq u with ⟨hz,hm⟩ | ⟨i,hi⟩
  · have hθ : θ = 1 := T.unique _ _ ct (IsLocallyConstant.const 1)
      ht (fun _ _ => rfl) tf (tt.trans hz)
    obtain ⟨F,V,hf,hv,e,ef,ev⟩ := hm.conj C
    obtain ⟨U,_,_,_,hU,lc⟩ := T.integral hpq B.p_mem ca pa hf hv e (fa.trans ef.symm) (ta.trans ev.symm)
    refine ⟨U,fun g => ⟨(hU g).1,?_⟩,lc⟩
    rw [(hU g).2,MonoidHom.comp_apply,hθ,MonoidHom.one_apply,map_one]
  · let d := B.char.comp θ
    let V := GeneralLinearGroup.map (proj 𝔪 h) C
    let P := (GeneralLinearGroup.map (proj 𝔪 h)).comp ((pivotHom i).comp d)
    have he (g : H) : ((MulAut.conj V).toMonoidHom.comp P) g =
        V * GeneralLinearGroup.map (proj 𝔪 h) (pivot i (B.char (θ g))) * V⁻¹ := rfl
    have hA : A = (MulAut.conj V).toMonoidHom.comp P := by
      refine T.unique _ _ ca (ct.comp (fun x =>
        V*GeneralLinearGroup.map (proj 𝔪 h) (pivot i (B.char x))*V⁻¹)) ?_ ?_ ?_ ?_
      · have e : (p:trunc 𝔪 h) ∈ layerIdeal 𝔪 h := by
          rw [← map_natCast (proj 𝔪 h)]
          exact Ideal.mem_map_of_mem _ B.p_mem
        exact T.kill hpq e (layer_nilpotent _ _) ca pa
      · intro g hg
        rw [MonoidHom.mem_ker,he,MonoidHom.mem_ker.mp (ht hg),map_one,pivot_one,map_one,
          mul_one,mul_inv_cancel]
      · rw [he,tf,map_one,pivot_one,map_one,mul_one,mul_inv_cancel,fa]
      · rw [he,tt,← hi]
        exact ta
    rw [hA]
    exact ⟨_,(pivot_integral i (ct.comp B.char)).conj C⟩

#print axioms Parameters.at_tame
end NewProof.Bootstrap
end
