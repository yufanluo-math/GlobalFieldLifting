module

public import Unconditional.ShapiroUpper

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]


set_option backward.isDefEq.respectTransparency false

section
variable {R : Type} [CommRing R] {A B D : Action R G} (i : A.Hom B) (r : B.Hom A)
    (hr : Function.LeftInverse r.map i.map)

include hr in
def complement : (cok i).Hom B where
  map := i.map.range.liftQ (LinearMap.id - i.map.comp r.map) (by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hr,sub_self])
  equiv g t := by
    obtain ⟨x,rfl⟩ := i.map.range.mkQ_surjective t
    change B.act g x - i.map (r.map (B.act g x)) = B.act g (x - i.map (r.map x))
    rw [r.equiv,i.equiv,map_sub]

include hr in
theorem complement_left : Function.LeftInverse (proj i).map (complement i r hr).map := by
  intro t
  obtain ⟨x,rfl⟩ := i.map.range.mkQ_surjective t
  change (proj i).map (x - i.map (r.map x)) = (proj i).map x
  rw [map_sub,(quotientExact i hr.injective).zero,sub_zero]

variable [IsTopologicalGroup G]
include hr in
theorem h2_left : Function.LeftInverse (h2 r) (h2 i) := by
  intro t
  obtain ⟨z,rfl⟩ := A.d1.range.mkQ_surjective t
  change class2 A (z2 r (z2 i z)) = class2 A z
  exact congrArg (class2 A) (Subtype.ext (funext (fun g => funext (fun h => hr (z.val g h)))))

include hr in
theorem small_summand (b : Small B) : Small A := by
  haveI := b.fin
  haveI := b.finZ
  haveI := b.fin2
  exact ⟨Finite.of_injective _ hr.injective,
    Finite.of_injective _ (i.z_injective hr.injective),
    Finite.of_injective _ (h2_left i r hr).injective⟩


theorem ratio_exact {i : A.Hom B} {s : B.Hom D} (ex : Action.Exact i s)
    (surj : Function.Surjective (h2 s)) (a : Small A) (d : Small D) :
    ratio A * ratio D = ratio B := by
  have b := small_extension ex a d
  have hm := card_exact i.map.toAddMonoidHom s.map.toAddMonoidHom ex.inj ex.onto ex.exact
  have he := card_H2_range ex
  have hs : (h2 s).toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr surj
  rw [hs,Nat.card_congr AddSubgroup.topEquiv.toEquiv] at he
  have pos {T : Action R G} (h : Small T) :
      (0 : ℚ) < (Nat.card T.H2 : ℚ) * (Nat.card T.M : ℚ) := by
    haveI := h.fin
    haveI := h.fin2
    exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  rw [ratio,ratio,ratio,div_mul_div_comm,div_eq_div_iff
    (mul_pos (pos a) (pos d)).ne' (pos b).ne']
  norm_cast
  change Nat.card B.M = _ at hm
  rw [← mul_assoc,he,hm]
  ring
end

theorem summand [IsTopologicalGroup G] {A B : Action ℤ G}
    (i : A.Hom B) (r : B.Hom A) (hr : Function.LeftInverse r.map i.map) (b : Upper B)
    (hd : Small (cok i) → ratio (cok i) ≤ 1) :
    Upper A := by
  have a := small_summand i r hr b.small
  have e := complement_left i r hr
  have d := small_summand _ _ e b.small
  have h := ratio_exact (quotientExact i hr.injective) (h2_left _ _ e).surjective a d
  refine ⟨a,b.le.trans ?_⟩
  rw [← h]
  exact mul_le_of_le_one_right a.ratio_pos.le (hd d)

#print axioms summand
end GlobalProof.FF.Shapiro
end
