module

public import GlobalProof.Finiteness
public import GlobalProof.Scalar

@[expose] public section


/-! A locally constant two-cochain on the absolute group factors
through a quotient unramified outside a finite nonempty set. -/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof
open scoped Classical
set_option maxRecDepth 9000
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 98000

variable {K : Type} [Field K] (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]
local notation "G" => Gal(AlgebraicClosure K/K)

include F in
theorem finite_two (M : Frame K) {A : Type} {b : G → G → A}
    (lc : IsLocallyConstant (Function.uncurry b)) :
    ∃ S : Finset (FinPrime K), S.Nonempty ∧ Inertia.Supported₂ M.sites S b := by
  let : CompactSpace G := ag_compact K
  let : TotallyDisconnectedSpace G := ag_totallyDisconnected K
  let U : Set (G × (G × G)) := {w | b (w.2.1*w.1) w.2.2 = b w.2.1 w.2.2 ∧
      b w.2.1 (w.2.2*w.1) = b w.2.1 w.2.2}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨a,x,y⟩ ⟨hx,hy⟩
    have h1 : IsLocallyConstant (fun w : G × (G × G) => b (w.2.1*w.1) w.2.2) :=
      lc.comp_continuous ((continuous_snd.fst.mul continuous_fst).prodMk continuous_snd.snd)
    have h2 : IsLocallyConstant (fun w : G × (G × G) => b w.2.1 (w.2.2*w.1)) :=
      lc.comp_continuous (continuous_snd.fst.prodMk (continuous_snd.snd.mul continuous_fst))
    have h3 : IsLocallyConstant (fun w : G × (G × G) => b w.2.1 w.2.2) :=
      lc.comp_continuous continuous_snd
    filter_upwards [h1.eventually_eq (a,x,y),h2.eventually_eq (a,x,y),
      h3.eventually_eq (a,x,y)] with w e d f
    exact ⟨e.trans (hx.trans f.symm),d.trans (hy.trans f.symm)⟩
  have hinc : ({1} : Set G) ×ˢ (Set.univ : Set (G × G)) ⊆ U := by
    rintro ⟨a,x,y⟩ ⟨ha,_⟩
    have : a = 1 := ha
    simp [U,this]
  obtain ⟨W,V,hw,_,hw1,hv,hsub⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ ho hinc
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hw (hw1 rfl)
  let N := (H : Subgroup G)
  let : N.Normal := H.isNormal'
  let : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology H.toOpenSubgroup.isOpen
  let π := QuotientGroup.mk' N
  have lcπ : IsLocallyConstant (π : G → G ⧸ N) :=
    (IsLocallyConstant.of_discrete (id : G ⧸ N → G ⧸ N)).comp_continuous
      (QuotientGroup.continuous_mk (N := N))
  let R := finite_ramification_lc F lcπ
  obtain ⟨u⟩ := nonempty_prime F (K:=K)
  refine ⟨insert u R.toFinset,Finset.insert_nonempty _ _,?_⟩
  intro t ht g hg x y
  have hu : Unramified π (M.sites.prime t) := by
    by_contra h
    exact ht (Finset.mem_insert_of_mem (R.mem_toFinset.mpr h))
  obtain ⟨z,hz,rfl⟩ := hg
  have he : π z.val = 1 := hu t.1.w t.1.liesOver z hz
  have hn : z.val ∈ N := (QuotientGroup.eq_one_iff (N := N) z.val).mp he
  exact hsub (show (z.val,x,y) ∈ W ×ˢ V from ⟨hH hn,hv (Set.mem_univ _)⟩)

#print axioms finite_two
end GlobalProof.FF.Scalar
end
