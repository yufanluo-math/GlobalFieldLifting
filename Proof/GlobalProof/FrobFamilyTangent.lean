module

public import GlobalProof.FrobFamilyInterval

@[expose] public section


/-!
# Saturated lattices with varying eigenvalue gaps

Adapted from AuxTameSaturation, AuxTameRank, AuxTameFrame and
AuxTameReduction. A common numerator D for inverting the off-diagonal
coefficients suffices, even when their valuations are different.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof NewProof.AuxTame Matrix LiftingAudit IsDiscreteValuationRing
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {i j : I}
    {D y π : R} {x : I → Rˣ} {h : i ≠ j}
local notation "M" => Matrix I I R

section
variable [IsDomain R]
theorem upper_inertia_for_any_solution (gap : Upper D x) (hD : D ≠ 0)
    {z : Bool → M} (hz : z ∈ tangent D x h y) {U : M}
    (hU : ∀ a b, a ≠ b → cob (X x) U a b = D * z false a b) :
    ∃ b : R, D • z true = cob (Y h y) U + b • N i j := by
  obtain ⟨_,_,V,c,hV,hc⟩ := hz
  obtain ⟨d,hd⟩ := gap.inertia_difference hD h y (U := V) (V := U)
    (fun a b hab => (hV a b hab).trans (hU a b hab).symm)
  exact ⟨d+c,by rw [hc,add_smul,← hd]; abel⟩

theorem upper_tangent_saturated (gap : Upper D x) (hD : D ≠ 0) {r : R} (hr : r ≠ 0)
    (z : Bool → M) (hz : r • z ∈ tangent D x h y) : z ∈ tangent D x h y := by
  have ht := hz.1
  have ha := hz.2.1
  rw [Pi.smul_apply,trace_smul,smul_eq_mul] at ht
  rw [Pi.smul_apply,map_smul,smul_eq_mul] at ha
  obtain ⟨U,hU⟩ := gap.solve (z false)
  obtain ⟨b,hb⟩ := upper_inertia_for_any_solution gap hD hz (U := r • U) (by
    intro a c hac
    rw [map_smul,Matrix.smul_apply,hU a c hac,Pi.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_left_comm])
  have eq : r • (D • z true - cob (Y h y) U) = b • N i j := by
    rw [smul_sub,smul_comm r D,← map_smul,sub_eq_iff_eq_add,add_comm]
    exact hb
  obtain ⟨c,hc⟩ := cancel_root i j hr _ ⟨b,eq⟩
  refine ⟨(mul_eq_zero.mp ht).resolve_left hr,(mul_eq_zero.mp ha).resolve_left hr,
    U,c,hU,?_⟩
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hc

theorem upper_vertical_root (gap : Upper D x) (hD : D ≠ 0)
    {z : Bool → M} (hz : z ∈ tangent D x h y) (h0 : z false = 0) :
    ∃ b : R, z true = b • N i j := by
  obtain ⟨b,hb⟩ := upper_inertia_for_any_solution gap hD hz (U := 0)
    (by intro a c _; rw [h0,map_zero]; simp)
  rw [map_zero,zero_add] at hb
  exact cancel_root i j hD _ ⟨b,hb⟩

theorem upper_unramified (gap : Upper D x) (hD : D ≠ 0) (z : Bool → M) (h : i ≠ j) :
    z ∈ tangent D x h 0 ↔ (z false).trace = 0 ∧ alpha i j (z false) = 0 ∧
      ∃ b : R, z true = b • N i j := by
  have hz (U : M) : cob (Y h (0:R)) U = 0 := by
    change U - (Y h (0:R)).val * U * (Y h (-(0:R))).val = 0
    rw [neg_zero,Y_val,zero_smul,add_zero,one_mul,mul_one,sub_self]
  constructor
  · rintro ⟨ht,ha,U,b,_,hb⟩
    rw [hz,zero_add] at hb
    exact ⟨ht,ha,cancel_root i j hD _ ⟨b,hb⟩⟩
  · rintro ⟨ht,ha,b,hb⟩
    obtain ⟨U,hU⟩ := gap.solve (z false)
    exact ⟨ht,ha,U,D*b,hU,by rw [hz,zero_add,hb,smul_smul]⟩

end

theorem upper_read_injective [IsDomain R] (gap : Upper D x) (hD : D ≠ 0) {P Q : M}
    (hp : P.trace = 0) (hq : Q.trace = 1)
    (ap : alpha i j P = 1) (aq : alpha i j Q = 0) :
    Function.Injective (read D x h y P Q) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨z,t⟩ he
  change z.val false + z.val true i j • P + t • Q = 0 at he
  have ht := congrArg Matrix.trace he
  have ha := congrArg (alpha i j) he
  have tel : t = 0 := by
    simpa only [trace_add,trace_smul,hp,hq,z.property.1,smul_zero,smul_eq_mul,mul_zero,mul_one,
      zero_add,trace_zero] using ht
  have bzero : z.val true i j = 0 := by
    simpa only [map_add,map_smul,ap,aq,z.property.2.1,smul_zero,smul_eq_mul,mul_zero,mul_one,
      zero_add,add_zero,map_zero] using ha
  have hf : z.val false = 0 := by simpa only [bzero,tel,zero_smul,add_zero] using he
  obtain ⟨b,hb⟩ := upper_vertical_root gap hD z.property hf
  have hzero : b = 0 := by simpa [hb,N] using bzero
  refine Prod.ext (Subtype.ext (funext fun k => ?_)) tel
  cases k
  · exact hf
  · exact hb.trans (by rw [hzero,zero_smul]; rfl)

theorem upper_read_range (gap : Upper D x) {P Q : M} (hp : P.trace = 0) (hq : Q.trace = 1)
    (ap : alpha i j P = 1) (aq : alpha i j Q = 0) (A : M) :
    D • A ∈ LinearMap.range (read D x h y P Q) := by
  let H := horizontal i j P Q A
  obtain ⟨ht,ha⟩ := horizontal_mem hp hq ap aq A
  obtain ⟨U,hU⟩ := gap.solve H
  let V := cob (Y h y) U
  let b := D * alpha i j A - V i j
  let z := pair (D • H) (V + b • N i j)
  have hz : z ∈ tangent D x h y := by
    refine ⟨?_,?_,D • U,D*b,?_,?_⟩
    · change (D • H).trace = 0
      rw [trace_smul,show H.trace = 0 from ht,smul_zero]
    · change alpha i j (D • H) = 0
      rw [map_smul,show alpha i j H = 0 from ha,smul_zero]
    · intro a c hac
      rw [map_smul,Matrix.smul_apply,hU a c hac]
      rfl
    · change D • (V + b • N i j) = _
      rw [smul_add,smul_smul,map_smul]
  refine ⟨(⟨z,hz⟩,D * A.trace),?_⟩
  have hb : z true i j = D * alpha i j A := by
    change (V + b • N i j : M) i j = _
    simp [N,b]
  change D • H + z true i j • P + (D * A.trace) • Q = _
  rw [hb,← smul_smul,← smul_smul,← smul_add,← smul_add]
  change D • (A - alpha i j A • P - A.trace • Q + alpha i j A • P + A.trace • Q) = _
  congr 1
  abel

theorem upper_tangent_rank [IsDomain R] [IsPrincipalIdealRing R]
    (gap : Upper D x) (hD : D ≠ 0) (h : i ≠ j) (y : R) :
    Module.finrank R (tangent D x h y) = Fintype.card I ^ 2 - 1 := by
  obtain ⟨P,Q,hp,hq,ap,aq⟩ := split_functionals (R := R) h
  let f := read D x h y P Q
  have hf : Function.Injective f := upper_read_injective gap hD hp hq ap aq
  let g : M →ₗ[R] LinearMap.range f :=
    (D • LinearMap.id).codRestrict _ (fun A => upper_read_range gap hp hq ap aq A)
  have hg : Function.Injective g := fun _ _ e =>
    smul_right_injective M hD (congrArg Subtype.val e)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hge := LinearMap.finrank_le_finrank_of_injective hg
  rw [← (LinearEquiv.ofInjective f hf).finrank_eq] at hge
  have heq := le_antisymm hle hge
  rw [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one] at heq
  rw [sq,← heq,Nat.add_sub_cancel]

theorem upper_rotated_saturated [IsDomain R] (P : GL I R)
    (gap : Upper D x) (hD : D ≠ 0) (hπ : π ≠ 0)
    (z : Bool → M) (hz : π • z ∈ rotated P D x h y) :
    z ∈ rotated P D x h y := by
  obtain ⟨w,hw,he⟩ := hz
  have he' : π • (act P).symm z = w := by
    apply (act P).injective
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact he.symm
  exact ⟨_,upper_tangent_saturated gap hD hπ _ (he'.symm ▸ hw),
    (act P).apply_symm_apply z⟩

theorem upper_rotated_rank [IsDomain R] [IsPrincipalIdealRing R] (P : GL I R)
    (gap : Upper D x) (hD : D ≠ 0) (h : i ≠ j) (y : R) :
    Module.finrank R (rotated P D x h y) = Fintype.card I ^ 2 - 1 :=
  ((act P).finrank_map_eq _).trans (upper_tangent_rank gap hD h y)

variable {S : Type} [CommRing S]
theorem upper_unramified_image [IsDomain R] (gap : Upper D x) (hD : D ≠ 0) (h : i ≠ j)
    (f : R →+* S) (hf : Function.Surjective f) (A B : Matrix I I S) :
    (∃ z ∈ tangent D x h 0, f.mapMatrix (z false) = A ∧ f.mapMatrix (z true) = B) ↔
      A.trace = 0 ∧ (if Fintype.card I = 2 then A i i else A i i - A j j) = 0 ∧
      ∃ u : S, B = u • N i j := by
  change _ ↔ A.trace = 0 ∧ alpha i j A = 0 ∧ _
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    obtain ⟨ht,ha,b,hb⟩ := (upper_unramified gap hD z h).mp hz
    exact ⟨by rw [← map_trace,ht,map_zero],by rw [← map_alpha,ha,map_zero],
      f b,by rw [hb,map_smul_matrix,map_root]⟩
  · rintro ⟨ht,ha,b,rfl⟩
    obtain ⟨Z,ht',ha',hZ⟩ := lift_horizontal h f hf ht ha
    obtain ⟨c,rfl⟩ := hf b
    refine ⟨pair Z (c • N i j),(upper_unramified gap hD _ h).mpr ⟨ht',ha',c,rfl⟩,hZ,?_⟩
    change f.mapMatrix (c • N i j) = _
    rw [map_smul_matrix,map_root]

#print axioms upper_rotated_saturated
#print axioms upper_rotated_rank
#print axioms upper_unramified_image
end GlobalProof.FF.TameBounds
end
