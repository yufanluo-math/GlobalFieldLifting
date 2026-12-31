module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import MarkedRootTameFiniteReading433
public import MarkedToralPrincipalPGroup433
public import MarkedToralIntegralContinuity433

@[expose] public section


/-! An integral residually trivial matrix is the image of any prescribed
generator of actual tame inertia when the residue characteristic differs
from the coefficient characteristic. -/
noncomputable section
namespace LiftingAudit.MarkedRoot
open Matrix GroundTheory.LocalField ValuativeRel
set_option Elab.async false
set_option maxHeartbeats 1300000

private def cyclic_map {H : Type*} [Group H] (a : H) (n : ℕ) (hn : a^n=1) :
    Multiplicative (ZMod n) →* H :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n
    ⟨zmultiplesHom (Additive H) (Additive.ofMul a),by
      change Additive.ofMul (a^(n:ℤ))=Additive.ofMul (1:H)
      rw [zpow_natCast,hn]⟩)

private theorem cyclic_generator {H : Type*} [Group H] (a : H) (n : ℕ) (hn : a^n=1) :
    cyclic_map a n hn (Multiplicative.ofAdd 1)=a := by
  unfold cyclic_map
  simp only [AddMonoidHom.coe_toMultiplicativeLeft,Function.comp_apply]
  have h : Multiplicative.toAdd (Multiplicative.ofAdd (1:ZMod n))=((1:ℤ):ZMod n) := by simp
  rw [h,ZMod.lift_coe]
  exact zpow_one a

theorem graph_extension {J H : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [CompactSpace J] [T2Space J] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (t : J) (ht : DenseRange (fun a : ℤ => t^a)) (Y : H)
    {K : ℕ → Type*} [∀ m, Group (K m)] (q : ∀ m, H →* K m) (cq : ∀ m, IsLocallyConstant (q m))
    (sep : ∀ U : H, (∀ m, q m U=1) → U=1)
    (w : ∀ m, J →* K m) (cw : ∀ m, IsLocallyConstant (w m)) (hw : ∀ m, w m t=q m Y) :
    ∃ u : J →* H, Continuous u ∧ u t=Y := by
  let a : J×H := (t,Y)
  let S := (Subgroup.zpowers a).topologicalClosure
  let f := (MonoidHom.fst J H).comp S.subtype
  let g := (MonoidHom.snd J H).comp S.subtype
  let : CompactSpace S := isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  have cg : Continuous g := continuous_snd.comp continuous_subtype_val
  let aS : S := ⟨a,Subgroup.le_topologicalClosure _ ⟨1,by simp⟩⟩
  have fa : f aS=t := rfl
  have sf : Function.Surjective f := by
    have hc : IsClosed (Set.range f) := (isCompact_range cf).isClosed
    have hs : Set.range (fun n : ℤ => t^n) ⊆ Set.range f := by
      rintro _ ⟨n,rfl⟩
      exact ⟨aS^n,(map_zpow f aS n).trans (congrArg (·^n) fa)⟩
    exact fun x => closure_minimal hs hc (ht x)
  have ih : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : x.val.1=1 := MonoidHom.mem_ker.mp hx
    change x=1
    apply Subtype.ext
    apply Prod.ext hx'
    apply sep
    intro m
    have c₁ := (cw m).comp_continuous (continuous_fst (X := J) (Y := H))
    have c₂ := (cq m).comp_continuous (continuous_snd (X := J) (Y := H))
    have ce : IsLocallyConstant (fun z : J×H => w m z.1/q m z.2) := c₁.div c₂
    have all : (S : Set (J×H)) ⊆ {z : J×H | w m z.1/q m z.2=1} := by
      apply closure_minimal _ (ce.isClosed_fiber 1)
      rintro _ ⟨n,rfl⟩
      change w m (t^n)/q m (Y^n)=1
      rw [map_zpow,map_zpow,hw,div_self']
    have h := div_eq_one.mp (all x.property)
    rw [hx',map_one] at h
    exact h.symm
  let e := MulEquiv.ofBijective f ⟨ih,sf⟩
  let h := cf.homeoOfEquivCompactToT2 (f := e.toEquiv)
  refine ⟨g.comp e.symm.toMonoidHom,cg.comp h.symm.continuous,?_⟩
  change g (e.symm t)=Y
  rw [show t=e aS from fa.symm,e.symm_apply_apply]
  rfl

variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "deg" => markedToralTameDegree433 (K := F) (Ω := Ω)
variable {O I k : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
  [Fintype I] [DecidableEq I] [Field k]

theorem original_integral_inertia (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : (p : 𝓀[F])≠0) (π : O) (hπ : Irreducible π)
    (e : PrincipalAdicQuotient π 1 ≃+* k) (t : (deg).ker) (ht : DenseRange (fun a : ℤ => t^a))
    (Y : GL I O) (hY : GeneralLinearGroup.map (principalAdicMk π 1) Y=1) :
    ∃ f : (deg).ker →* GL I O, Continuous f ∧ f t=Y := by
  let : IsClosed (wildInertiaGroup F Ω : Set (Gal(Ω/F))) := InfiniteGalois.fixingSubgroup_isClosed (tameExtension F Ω)
  have closed : IsClosed ((deg).ker : Set (Gal(Ω/F) ⧸ wildInertiaGroup F Ω)) :=
    isClosed_singleton.preimage markedToral_tameDegreeContinuous433
  let : CompactSpace (deg).ker := isCompact_iff_compactSpace.mp closed.isCompact
  let : CompactSpace (Matrix I I O) := inferInstanceAs (CompactSpace (I → I → O))
  let : CompactSpace (GL I O) := inferInstanceAs (CompactSpace (Matrix I I O)ˣ)
  let q (m : ℕ) := GeneralLinearGroup.map (n := I) (principalAdicMk π (m+1))
  have hw (m : ℕ) : ∃ u : (deg).ker →* GL I (PrincipalAdicQuotient π (m+1)), IsLocallyConstant u ∧ u t=q m Y := by
    let n : ℕ+ := ⟨p^m,pow_pos (Fact.out : p.Prime).pos _⟩
    have hn : ((n:ℕ):𝓀[F])≠0 := by simpa only [n,PNat.mk_coe,Nat.cast_pow] using pow_ne_zero m hp
    obtain ⟨w,cw,wt⟩ := original_finite_reading n hn t ht
    have hy := markedToral_principalPower433 π p e Y hY m
    let f := cyclic_map (q m Y) (p^m) hy
    refine ⟨f.comp w,cw.comp f,?_⟩
    change f (w t)=_
    rw [wt]
    exact cyclic_generator (q m Y) _ hy
  choose w cw h using hw
  exact graph_extension t ht Y q (fun m => markedToral_finiteReductionLocallyConstant433 π hπ (m+1))
    (markedToral_integralMatrixSeparated433 π hπ) w cw h

#print axioms graph_extension
#print axioms original_integral_inertia
end LiftingAudit.MarkedRoot
