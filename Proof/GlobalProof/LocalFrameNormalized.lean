module

public import GlobalProof.LocalFrame
public import GlobalProof.LocalFrameGenerator
public import NewProof.SelmerRootSequence

@[expose] public section


/-!
# A common orientation for all powers of p

A single tame generator at each prolongation is chosen compatibly with
the given global roots of unity. The local radical lies in the separable
closure because p is a unit in the local ring.
-/
noncomputable section
namespace GlobalProof.FF
open GroundTheory.LocalField ValuativeRel NewProof.Local NewProof.Selmer.Number
variable {K : Type} [Field K] {p : ℕ}
namespace LocalComparison
variable {a : Point K} {F E : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] (C : LocalComparison a F E)
local notation "Ω" => AlgebraicClosure K

def Normalized (r : RootSequence Ω p) (τ : D a) : Prop :=
  ∃ π : 𝒪[F], Irreducible π ∧ ∀ n : ℕ, ∃ b : E,
    b^(p^n) = algebraMap F E (π:F) ∧ C.j ((C.e.symm τ) b) = C.B (r.val n) * C.j b

include C in
theorem p_unit [Fact p.Prime] (c : Cross K p) : IsUnit (p : 𝒪[F]) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast]
  change (p : 𝓀[F]) ≠ 0
  intro he
  have h : (p : IsLocalRing.ResidueField a.v.val) = 0 := C.residue.injective
    (by rw [map_natCast,he,map_zero])
  exact away c a.v (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)

theorem root_sequence [Fact p.Prime] (c : Cross K p) (r : RootSequence Ω p) :
    ∃ ζ : ℕ → E, (∀ n, IsPrimitiveRoot (ζ n) (p^n)) ∧
      (∀ n, ζ (n+1)^p = ζ n) ∧ ∀ n, C.B (r.val n) = C.j (ζ n) := by
  have hp : (p : 𝓀[F]) ≠ 0 := by
    have h := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (C.p_unit c)
    rw [map_natCast] at h
    exact h
  choose ζ hζ using fun n => C.local_root (m:=p^n)
    (by rw [Nat.cast_pow]; exact pow_ne_zero n hp) (r.primitive n).pow_eq_one
  have he (n) := (hζ n).1
  refine ⟨ζ,?_,?_,he⟩
  · intro n
    have hz := (r.primitive n).map_of_injective C.B.injective
    rw [he] at hz
    refine ⟨?_,?_⟩
    · apply C.j.injective
      change C.j ((ζ n) ^ (p^n)) = C.j 1
      rw [map_pow,map_one]
      exact hz.pow_eq_one
    · intro m hm
      apply hz.dvd_of_pow_eq_one
      rw [← map_pow,hm,map_one]
  · intro n
    apply C.j.injective
    change C.j ((ζ (n+1)) ^ p) = C.j (ζ n)
    rw [map_pow,← he,← he,← map_pow,r.step]

variable (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
include F₀

theorem normalized_at_point [Fact p.Prime] (c : Cross K p) (r : RootSequence Ω p) :
    ∃ φ τ : D a, C.Normalized r τ ∧ τ ∈ I a ∧ ArithmeticFrobenius a φ ∧
      NewProof.Local.Unramified (I a) φ ∧
      ∃ P : Presentation (I a) φ τ (norm a.v), P.W.Normal := by
  let : ValuativeRel E := algebraicValuativeRel F E
  let : TopologicalSpace E := algebraicTopology F E
  let : IsValuativeTopology E := algebraicTopology_isValuativeTopology F E
  let : ValuativeExtension F E := algebraicValuativeRel_valuativeExtension F E
  obtain ⟨ζ,hζ,hstep,he⟩ := C.root_sequence c r
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨τ,ht,hg,hb⟩ := LocalFrame.simultaneous_generator
    (C.p_unit c) π hπ ζ hζ hstep
  obtain ⟨φ,hφ⟩ := unramifiedDegree_surjective (K:=F) («Ω»:=E) (Multiplicative.ofAdd 1)
  refine ⟨C.e φ,C.e τ,⟨π,hπ,?_⟩,C.at_marks F₀ hφ ht hg⟩
  intro n
  obtain ⟨b,hpow,hact⟩ := hb n
  exact ⟨b,hpow,by rw [C.e.symm_apply_apply,hact,map_mul,he]⟩

end LocalComparison

theorem normalizedFrame (F₀ : Type) [Field F₀] [Finite F₀]
    [Algebra (RatFunc F₀) K] [FunctionField F₀ K] [Fact p.Prime] (c : Cross K p)
    (L : ∀ a : Point K, LocalModel a) (r : RootSequence (AlgebraicClosure K) p) :
    ∃ M : Frame K, ∀ a, (L a).comparison.Normalized r (M.τ a) := by
  choose φ τ hn ht hf hd P hp using fun a => (L a).comparison.normalized_at_point F₀ c r
  exact ⟨⟨finite_residue F₀,φ,τ,ht,hf,hd,P,hp⟩,hn⟩

#print axioms LocalComparison.root_sequence
#print axioms LocalComparison.normalized_at_point
#print axioms normalizedFrame
end GlobalProof.FF
end
