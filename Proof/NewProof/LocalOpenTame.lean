module

public import NewProof.LocalTameAffine
public import NewProof.LocalGeneral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The primary tame presentation descends to every open subgroup.
The degree quotient is chosen after the inertia quotient, so it
also controls the order of the translated Frobenius in that quotient. -/
noncomputable section
namespace NewProof.Local

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group E] [Finite E] {P H : Subgroup G} [P.Normal] {φ τ : G} {p q : ℕ}
  [Fact p.Prime] (u : PrimaryTame P φ τ p q)

namespace TameWords
include u in
theorem Generators.realize (g : Generators P H φ τ p) (hq : p.Coprime q) (F T : E)
    (ht : ∃ r : ℕ, T^(p^r) = 1) (hr : F*T*F⁻¹ = T^(q^g.a)) :
    ∃ C : H →* E, IsLocallyConstant C ∧ P.comap H.subtype ≤ C.ker ∧ C g.f = F ∧ C g.t = T := by
  obtain ⟨r,hr'⟩ := ht
  let : NeZero (g.d*p^r) := ⟨(Nat.mul_pos g.dpos (pow_pos (Fact.out : p.Prime).pos _)).ne'⟩
  obtain ⟨A,ha,hp,ht⟩ := inertia_test g u hq r
  let m := orderOf F * orderOf (A g.f)
  have hm : 0 < m := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  let : NeZero (g.a*m) := ⟨(Nat.mul_pos g.apos hm).ne'⟩
  obtain ⟨B,hb,hp',hbt,hf⟩ := degree_test g u hm
  let C := A.prod B
  have hc : P.comap H.subtype ≤ C.ker := fun _ h => Prod.ext (hp h) (hp' h)
  have rel := MonoidHom.mem_ker.mp (hc (g.rel u))
  rw [map_div,map_mul,map_mul,map_inv,map_pow,div_eq_one] at rel
  refine transfer g.gen C (ha.prodMk hb) hc rel F T hr ?_
  intro x y a b he
  have e₁ := congrArg (MonoidHom.fst _ _) he
  have e₂ := congrArg (MonoidHom.snd _ _) he
  simp only [map_mul,map_pow] at e₁ e₂
  change A g.t ^ x * A g.f ^ y = A g.t ^ a * A g.f ^ b at e₁
  change B g.t ^ x * B g.f ^ y = B g.t ^ a * B g.f ^ b at e₂
  rw [hbt,one_pow,one_pow,one_mul,one_mul] at e₂
  have hdeg := hf _ _ e₂
  have hv : F^y = F^b := pow_eq_pow_iff_modEq.mpr (hdeg.of_dvd (Nat.dvd_mul_right _ _))
  have hw : A g.f ^ y = A g.f ^ b :=
    pow_eq_pow_iff_modEq.mpr (hdeg.of_dvd (Nat.dvd_mul_left _ _))
  rw [hw] at e₁
  rw [hv,pow_eq_pow_of_modEq (ht _ _ (mul_right_cancel e₁)) hr']

end TameWords

variable [CompactSpace G] [TotallyDisconnectedSpace G]

include u in
theorem PrimaryTame.on_open (hq : p.Coprime q) (hH : IsOpen (H : Set G)) :
    ∃ (f t : H) (a : ℕ), 0 < a ∧ PrimaryTame (P.comap H.subtype) f t p (q^a) := by
  obtain ⟨g⟩ := TameWords.generators u hH
  exact ⟨g.f,g.t,g.a,g.apos,⟨g.gen,g.rel u,
    fun _ => TameWords.primary u hH g.tame _,
    fun F T => g.realize u hq F T⟩⟩

include u in
theorem PrimaryTame.tameData (hq : p.Coprime q) (hP : ProPrimeTo P p) : TameData P p := by
  refine ⟨hP,?_⟩
  intro H hH
  obtain ⟨f,t,a,_,h⟩ := u.on_open hq hH
  exact ⟨f,t,q^a,(Fact.out : p.Prime).coprime_iff_not_dvd.mp (hq.pow_right a),h⟩

#print axioms PrimaryTame.on_open
#print axioms PrimaryTame.tameData
end NewProof.Local
