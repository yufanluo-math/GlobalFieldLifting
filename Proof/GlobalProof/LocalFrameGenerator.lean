module

public import NewProof.LocalStandardPresentation

@[expose] public section


-- Adapted from NewProof.LocalSimultaneousGenerator. In positive characteristic
-- the local field has a separable closure and p is a unit.

/-! One tame generator normalized simultaneously at all levels.
The normalization constraints are nested closed sets inside the
closed set of generators. At each individual level the earlier
Kummer-coordinate construction supplies a point. -/
noncomputable section
namespace GlobalProof.FF.LocalFrame
open GroundTheory.LocalField GroundTheory.ProfCoh ValuativeRel LiftingAudit NewProof.Local

theorem compatible_roots {Ω : Type} [Field Ω] [IsSepClosed Ω] {p : ℕ} [NeZero (p : Ω)]
    (x : Ω) : ∃ b : ℕ → Ω, (∀ r, b r ^ (p^r) = x) ∧ ∀ r, (b (r+1))^p = b r := by
  choose root hroot using (fun y : Ω => IsSepClosed.exists_pow_nat_eq y p)
  let b (r : ℕ) := root^[r] x
  have hs (r : ℕ) : (b (r+1))^p = b r := by unfold b; rw [Function.iterate_succ_apply',hroot]
  refine ⟨b,?_,hs⟩
  intro r
  induction r with
  | zero => simp [b]
  | succ r ih => rw [pow_succ',pow_mul,hs,ih]

variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
  {p : ℕ} [Fact p.Prime]
local notation "G" => Gal(Ω/F)
local notation "I" => inertiaGroup F Ω

theorem simultaneous_generator (hp : IsUnit (p : 𝒪[F])) (a : 𝒪[F]) (ha : Irreducible a)
    (ζ : ℕ → Ω) (hζ : ∀ r, IsPrimitiveRoot (ζ r) (p^r)) (hcomp : ∀ r, ζ (r+1)^p = ζ r) :
    ∃ τ : G, τ ∈ I ∧ MarkedToralOriginalTameGenerator433 τ ∧
      ∀ r, ∃ b : Ω, b^(p^r) = algebraMap F Ω (a:F) ∧ τ b = ζ r * b := by
  have pp := (Fact.out : p.Prime).pos
  let : IsSepClosed Ω := IsSepClosure.sep_closed F
  let : NeZero (p : Ω) := ⟨by
    have h : (p : F) ≠ 0 := by
      intro he
      exact hp.ne_zero (Subtype.ext (by simpa using he))
    rw [← map_natCast (algebraMap F Ω)]
    exact (map_ne_zero (algebraMap F Ω)).mpr h⟩
  obtain ⟨b,hb,hs⟩ := compatible_roots (p:=p) (algebraMap F Ω (a:F))
  let C (r : ℕ) := {τ : G | τ ∈ I ∧ MarkedToralOriginalTameGenerator433 τ ∧
    τ (b r) = ζ r * b r}
  have closed (r : ℕ) : IsClosed (C r) := by
    have hl : IsLocallyConstant (fun g : G => g (b r)) := isLocallyConstant_apply (galAdd F Ω) _
    exact (InfiniteGalois.fixingSubgroup_isClosed (maximalUnramifiedExtension F Ω)).inter
      ((closed_generator (wildInertiaGroup F Ω) I).inter (hl.isClosed_fiber (ζ r * b r)))
  have nonempty (r : ℕ) : (C r).Nonempty := by
    let m : ℕ+ := ⟨p^r,pow_pos pp r⟩
    let z := (hζ r).isUnit m.property.ne'
    have hz : IsPrimitiveRoot z.unit (m : ℕ) :=
      IsPrimitiveRoot.coe_units_iff.mp (show IsPrimitiveRoot z.unit.val (p^r) by
        rw [z.unit_spec]; exact hζ r)
    have hb' : b r ≠ 0 := by
      intro h
      have h0 := hb r
      rw [h,zero_pow m.property.ne'] at h0
      exact ha.ne_zero (Subtype.ext ((map_eq_zero_iff _ (algebraMap F Ω).injective).mp h0.symm))
    let y := (isUnit_iff_ne_zero.mpr hb').unit
    have hy : y.val^(m:ℕ) = algebraMap F Ω (a:F) := hb r
    have hu : IsUnit ((m:ℕ) : 𝒪[F]) := by
      change IsUnit (((p^r:ℕ):𝒪[F]))
      rw [Nat.cast_pow]
      exact hp.pow r
    obtain ⟨_,τ,_,ht,hg,hr,_⟩ :=
      markedToral_originalMarksForPrescribedRoot433 m z.unit hz hu a ha y hy
    rw [z.unit_spec] at hr
    exact ⟨τ,ht,hg,hr⟩
  have anti : Antitone C := by
    apply antitone_nat_of_succ_le
    rintro r τ ⟨ht,hg,he⟩
    refine ⟨ht,hg,?_⟩
    rw [← hs r,map_pow,he,mul_pow,hcomp]
  have dir : Directed (· ⊇ ·) C :=
    fun i j => ⟨max i j,anti (le_max_left _ _),anti (le_max_right _ _)⟩
  obtain ⟨τ,hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C dir nonempty (fun r => (closed r).isCompact) closed
  have all := Set.mem_iInter.mp hτ
  exact ⟨τ,(all 0).1,(all 0).2.1,fun r => ⟨b r,hb r,(all r).2.2⟩⟩

#print axioms simultaneous_generator
end GlobalProof.FF.LocalFrame
