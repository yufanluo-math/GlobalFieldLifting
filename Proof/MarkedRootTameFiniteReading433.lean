module

public import MarkedToralPrescribedPrimitiveOriginalMarks433
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

@[expose] public section


/-! Each invertible Kummer level descends to the inertia subgroup of the
actual tame quotient. Its generator has the full order of that level. -/
noncomputable section
namespace LiftingAudit.MarkedRoot
open GroundTheory.LocalField ValuativeRel MarkedToralNativeInertia
set_option Elab.async false
set_option maxHeartbeats 1300000

theorem descend_reading {J D H : Type*} [Group J] [Group D] [Group H]
    [TopologicalSpace J] [TopologicalSpace D] (f : J →* D) (hf : Topology.IsQuotientMap f)
    (r : J →* H) (hr : IsLocallyConstant r) (h : f.ker ≤ r.ker) :
    ∃ v : D →* H, IsLocallyConstant v ∧ ∀ x, v (f x)=r x := by
  choose s hs using hf.surjective
  have well (x y : J) (eq : f x=f y) : r x=r y := by
    have hz : x/y∈f.ker := by rw [MonoidHom.mem_ker,map_div,eq,div_self']
    exact div_eq_one.mp ((map_div r x y).symm.trans (h hz))
  let v : D →* H :=
    { toFun := fun d => r (s d)
      map_one' := (well (s 1) 1 ((hs 1).trans f.map_one.symm)).trans r.map_one
      map_mul' := fun a b => (well _ (s a*s b) (by rw [hs,map_mul,hs,hs])).trans (r.map_mul _ _) }
  have eq (x : J) : v (f x)=r x := well _ x (hs _)
  refine ⟨v,?_,eq⟩
  intro U
  apply hf.isOpen_preimage.mp
  have he : f ⁻¹' (v ⁻¹' U)=r ⁻¹' U := by ext x; exact congrArg (·∈U) (eq x) |> eq_iff_iff.mp
  rw [he]
  exact hr U

theorem finite_generator_coordinate {J : Type*} [Group J] [TopologicalSpace J] {Ω : Type} [Field Ω]
    (n : ℕ+) (hn : Nat.card (rootsOfUnity (n:ℕ) Ω)=(n:ℕ)) (t : J) (ht : DenseRange (fun a : ℤ => t^a))
    (r : J →* rootsOfUnity (n:ℕ) Ω) (hr : IsLocallyConstant r) (hs : Function.Surjective r) :
    ∃ w : J →* Multiplicative (ZMod n), IsLocallyConstant w ∧ w t=Multiplicative.ofAdd 1 := by
  have hall (z : rootsOfUnity (n:ℕ) Ω) : z∈Subgroup.zpowers (r t) := by
    obtain ⟨x,rfl⟩ := hs z
    have hclosed : IsClosed (r ⁻¹' (Subgroup.zpowers (r t) : Set (rootsOfUnity (n:ℕ) Ω))) := ⟨hr (Subgroup.zpowers (r t) : Set (rootsOfUnity (n:ℕ) Ω))ᶜ⟩
    apply closure_minimal _ hclosed (ht x)
    rintro _ ⟨a,rfl⟩
    exact ⟨a,(map_zpow r t a).symm⟩
  have hp : IsPrimitiveRoot (r t).val (n:ℕ) := IsPrimitiveRoot.iff_orderOf.mpr
    ((orderOf_injective (rootsOfUnity (n:ℕ) Ω).subtype Subtype.val_injective (r t)).trans ((orderOf_eq_card_of_forall_mem_zpowers hall).trans hn))
  obtain ⟨e,he⟩ := markedToral_coordinatesForPrescribedRoot433 n (r t).val hp
  let log : rootsOfUnity (n:ℕ) Ω →* Multiplicative (ZMod n) := e.toAddMonoidHom.toMultiplicative
  refine ⟨log.comp r,hr.comp log,?_⟩
  change Multiplicative.ofAdd (e (Additive.ofMul (r t)))=Multiplicative.ofAdd 1
  exact congrArg Multiplicative.ofAdd (e.toEquiv.eq_symm_apply.mp (congrArg Additive.ofMul (Subtype.ext he.symm)))

variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "G" => Gal(Ω/F)
local notation "I" => inertiaGroup F Ω
local notation "W" => wildInertiaGroup F Ω
local notation "q" => QuotientGroup.mk' W
local notation "deg" => markedToralTameDegree433 (K := F) (Ω := Ω)

theorem original_finite_reading (n : ℕ+) (hn : ((n:ℕ) : 𝓀[F]) ≠ 0)
    (t : (deg).ker) (ht : DenseRange (fun a : ℤ => t^a)) :
    ∃ w : (deg).ker →* Multiplicative (ZMod n), IsLocallyConstant w ∧ w t=Multiplicative.ofAdd 1 := by
  let : IsClosed (W : Set G) := InfiniteGalois.fixingSubgroup_isClosed (tameExtension F Ω)
  let : IsSepClosed Ω := IsSepClosure.sep_closed F
  let : NeZero ((n:ℕ):Ω) := ⟨closure_cast_nonzero (F := F) (n:ℕ) hn⟩
  have hn' : (n:ℕ).Coprime (ringChar 𝓀[F]) :=
    ((Nat.Prime.coprime_iff_not_dvd (CharP.char_is_prime 𝓀[F] _)).mpr (fun h => hn ((CharP.cast_eq_zero_iff 𝓀[F] _ _).mpr h))).symm
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let j : Level F := ⟨n,hn⟩
  let r : I →* rootsOfUnity (n:ℕ) Ω := reading v hv j
  let f : I →* (deg).ker := ((q).comp (I).subtype).codRestrict _ (fun g => by
    change g.val∈(unramifiedDegree F Ω).ker
    rw [ker_unramifiedDegree]
    exact g.property)
  have cf : Continuous f := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have sf : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective W z.val
    have hi : x∈I := by
      change x∈(maximalUnramifiedExtension F Ω).fixingSubgroup
      rw [←ker_unramifiedDegree]
      change deg (q x)=1
      rw [hx]
      exact z.property
    exact ⟨⟨x,hi⟩,Subtype.ext hx⟩
  let : CompactSpace I := isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed (maximalUnramifiedExtension F Ω)).isCompact
  have hker : f.ker≤r.ker := by
    intro g hg
    have hw : g.val∈W := (QuotientGroup.eq_one_iff g.val).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hg : f g=1))
    let γ := chosenRoot (Ω := Ω) v hv j
    have hγ : (γ : Ω)∈tameExtension F Ω := by
      rw [tameExtension_eq_adjoin hv]
      exact IntermediateField.subset_adjoin F _ (Or.inr ⟨(n:ℕ),hn',chosenRoot_pow v hv j⟩)
    apply (coordinate_eq_one_iff v (n:ℕ) hn γ (chosenRoot_pow v hv j) g).mpr
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hw (γ:Ω) hγ
  obtain ⟨w,cw,hw⟩ := descend_reading f (cf.isClosedMap.isQuotientMap cf sf) r (reading_locallyConstant v hv j) hker
  have sur : Function.Surjective w := fun a => by
    obtain ⟨g,hg⟩ := reading_surjective (Ω := Ω) v hv j a
    exact ⟨f g,(hw g).trans hg⟩
  exact finite_generator_coordinate n (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω (n:ℕ)) t ht w cw sur

#print axioms descend_reading
#print axioms finite_generator_coordinate
#print axioms original_finite_reading
end LiftingAudit.MarkedRoot
