module

public import NewProof.LocalConstituent
public import NewProof.LocalTameFinite

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Passage from the finite pair-group argument to the actual open
type stabilizer, without requiring that the constituent representation
is faithful on P. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing
variable {G R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
  {p q : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
  {P H : Subgroup G} [P.Normal] {φ τ : H}

/-- The kernel of the projection from inertia to ℤₚ(1) is pro-prime-to-p. -/
def ProPrimeTo (P : Subgroup G) (p : ℕ) : Prop :=
  ∀ {E : Type} [Group E] [Finite E] (A : P →* E), IsLocallyConstant A →
    ¬ p ∣ Nat.card A.range

theorem PrimaryTame.stabilizer (u : PrimaryTame (P.comap H.subtype) φ τ p q)
    (hPH : P ≤ H) (ho : IsOpen (H : Set G)) (hp : ProPrimeTo P p)
    (i : ι) (t : (ResidueField R)ˣ →* Rˣ) (ht : ∀ x, residue R (t x).val = x.val)
    (A : P →* GL ι (ResidueField R)) (ha : IsLocallyConstant A) (hs : Schur A)
    (stable : ∀ g : H, ∃ V : GL ι (ResidueField R), ∀ y,
      A (MulAut.conjNormal g.val y) * V = V * A y) :
    ∃ U : H →* GL ι R, IsLocallyConstant U ∧ (∀ g, Normalized t (U g)) ∧
      ∀ x : P, GeneralLinearGroup.map (residue R) (U (Subgroup.inclusion hPH x)) = A x := by
  classical
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    (show IsClosed (H : Set G) from (⟨H,ho⟩ : OpenSubgroup G).isClosed).isCompact
  obtain ⟨N,hN,hopen,hker⟩ := open_kernel_in_stabilizer hPH A ha
  let : Finite (H ⧸ N) := Subgroup.quotient_finite_of_isOpen N hopen
  let : DiscreteTopology (H ⧸ N) := QuotientGroup.discreteTopology hopen
  let π := QuotientGroup.mk' N
  let α := Subgroup.inclusion hPH
  let f := π.comp α
  let B := f.range
  have hπ : IsLocallyConstant π := (IsLocallyConstant.iff_continuous π).mpr
    continuous_quotient_mk'
  have hf : IsLocallyConstant f := hπ.comp_continuous
    (show Continuous α from continuous_subtype_val.subtype_mk _)
  have hB (g : H) (x : P) :
      π g * f x * (π g)⁻¹ = f (MulAut.conjNormal g.val x) := by
    change π g * π (α x) * (π g)⁻¹ = π _
    rw [← map_inv,← map_mul,← map_mul]
    exact congrArg π (Subtype.ext rfl)
  let : B.Normal := by
    constructor
    intro y hy g
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨_,(hB g x).symm⟩
  have hc (g : H) (x : P) : MulAut.conjNormal (π g) (f.rangeRestrict x) =
      f.rangeRestrict (MulAut.conjNormal g.val x) := Subtype.ext (hB g x)
  have hx : f.rangeRestrict.ker ≤ A.ker := by
    intro x h
    apply hker
    exact (QuotientGroup.eq_one_iff (α x)).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
  obtain ⟨s,hss⟩ := f.rangeRestrict_surjective.hasRightInverse
  let T : B →* GL ι (ResidueField R) := f.rangeRestrict.liftOfRightInverse s hss ⟨A,hx⟩
  have hT (x : P) : T (f.rangeRestrict x) = A x := DFunLike.congr_fun
    (f.rangeRestrict.liftOfRightInverse_comp s hss ⟨A,hx⟩) x
  have hsT : Schur T := by
    intro X hX
    exact hs X (fun x => (hT x) ▸ hX (f.rangeRestrict x))
  have hst : ∀ g : H ⧸ N, ∃ V : GL ι (ResidueField R), ∀ y,
      T (MulAut.conjNormal g y) * V = V * T y := by
    intro g
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨V,hV⟩ := stable g
    refine ⟨V,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
    change T (MulAut.conjNormal (π g) (f.rangeRestrict x)) * V = V * T (f.rangeRestrict x)
    rw [hc,hT,hT,hV]
  let D := (QuotientGroup.mk' B).comp π
  have hD : Function.Surjective D :=
    QuotientGroup.mk_surjective.comp QuotientGroup.mk_surjective
  have hDP : P.comap H.subtype ≤ D.ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff (π x)).mpr ⟨⟨x.val,hx⟩,rfl⟩
  have hd : IsLocallyConstant D := hπ.comp (QuotientGroup.mk' B)
  let : (Subgroup.zpowers (D τ)).Normal := u.normal D hd hD hDP
  obtain ⟨hprim,hsub⟩ := u.inertia D hd hDP
  obtain ⟨_,L,U,hL,hU,hdet,_,hres⟩ := extend_constituent (P:=B) (γ:=π)
    u.unramified hπ (fun x hx => hsub hx) hprim (hp f hf) i t ht T hsT hst
  refine ⟨U,hU,hdet,fun x => ?_⟩
  have hin : α x ∈ Subgroup.closure (insert τ (P.comap H.subtype : Set H)) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ x.property)
  rw [hres _ hin (f.rangeRestrict x) rfl,(hL _).1,hT]

end NewProof.Local
