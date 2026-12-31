module

public import Unconditional.ExtensionModel
public import Unconditional.ExtensionRestriction
public import GlobalProof.Prolong
public import NewProof.SelmerEulerSequence

@[expose] public section


/-!
# Comparison of the local homomorphisms

Prime labels may be arbitrary, and each local embedding may use its
own prolongation and conjugating element. We identify the corresponding
decomposition groups with the groups from the chosen base prolongations.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof.Selmer GlobalProof.FF.Shapiro GlobalProof.FF.GlobalLong
open scoped Pointwise
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem res_injective {U B R : Type} [CommRing R] [Group U] [Group B] [TopologicalSpace U] [TopologicalSpace B]
    [IsTopologicalGroup U] [IsTopologicalGroup B]
    (T : NewProof.Selmer.Action R U) (u : B →* U) (hu : Continuous u)
    (v : U →* B) (hv : Continuous v) (he : ∀ x, u (v x) = x) :
    Function.Injective (T.res2 u hu) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := T.d1.range.mkQ_surjective x
  obtain ⟨b,lc,hb⟩ := (restriction_zero T z u hu).mp hx
  apply (Submodule.Quotient.mk_eq_zero T.d1.range).mpr
  refine ⟨⟨b ∘ v,lc.comp_continuous hv⟩,Subtype.ext (funext fun g => funext fun h => ?_)⟩
  have e := hb (v g) (v h)
  rw [he,he,← map_mul] at e
  exact e.symm

variable {K : Type} [Field K] {S : Finset (FinPrime K)} {V : Type}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "G" => NewProof.Selmer.Places.group (places K) S
local notation "π" => NewProof.Selmer.Places.proj (places K) S

structure Alignment (a : V → Point K) (l : ∀ i, D (a i) →* (places K).group S) where
  e : V ≃ S
  u : ∀ i, localGroup (e i).val →* D (a i)
  d : ∀ i, D (a i) →* localGroup (e i).val
  cu : ∀ i, Continuous (u i)
  cd : ∀ i, Continuous (d i)
  ud : ∀ i x, u i (d i x) = x
  t : V → (places K).group S
  conjugate : ∀ i g, l i (u i g) = t i * ((places K).proj S g.val) * (t i)⁻¹

theorem align (a : V → Point K) (inj : Function.Injective (fun i => (a i).v))
    (cover : ∀ v, v ∈ S ↔ ∃ i, (a i).v = v)
    (f : V → Γ) (l : ∀ i, D (a i) →* G)
    (eq : ∀ i x, l i x = π (f i * x.val * (f i)⁻¹)) : Nonempty (Alignment a l) := by
  let v (i : V) : S := ⟨(a i).v,(cover _).mpr ⟨i,rfl⟩⟩
  have hv : Function.Bijective v := by
    refine ⟨fun i j h => inj (congrArg Subtype.val h),fun w => ?_⟩
    obtain ⟨i,hi⟩ := (cover w.val).mp w.property
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective v hv
  choose g hg using fun i => transitive K (base (e i).val) (a i) rfl
  have gi (i : V) : (g i)⁻¹ • (a i).w = (base (e i).val).w := by
    rw [← hg,inv_smul_smul]
  refine ⟨e,fun i => conj (hg i),fun i => conj (gi i),
    fun i => conj_cont (hg i),fun i => conj_cont (gi i),?_,fun i => π (f i * g i),?_⟩
  · intro i x
    apply Subtype.ext
    change g i * ((g i)⁻¹ * x.val * ((g i)⁻¹)⁻¹) * (g i)⁻¹ = x.val
    simp [mul_assoc]
  intro i x
  rw [eq]
  change π (f i * (g i * x.val * (g i)⁻¹) * (f i)⁻¹) = _
  rw [← map_inv,← map_mul,← map_mul,mul_inv_rev]
  simp only [mul_assoc]

#print axioms align
end GlobalProof.FF.Extension
end
