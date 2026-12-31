module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import MarkedToralUnramifiedPowers433

@[expose] public section


/-! Split-group gluing through a prescribed pair of generators. The splitting
and gluing formulas through split_generators are the corresponding direct
proofs from the audit source SplitTamePresentation. The local modification
only uses centralization of inertia and is independent of any assumed
universal property of the maximal tame quotient. -/
noncomputable section
namespace LiftingAudit.MarkedToralSplit
open GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
set_option Elab.async false
set_option maxHeartbeats 1350000
universe u v w

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {B : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
variable (π : A →* B) (s : B →* A) (hs : Function.RightInverse s π)

private def act (b : B) : π.ker →* π.ker where
  toFun t := ⟨s b * t.1 * (s b)⁻¹, by
    change π (s b * t.1 * (s b)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show π t.1 = 1 from t.2, mul_one, mul_inv_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change s b * ((x : A) * (y : A)) * (s b)⁻¹ =
      (s b * x * (s b)⁻¹) * (s b * y * (s b)⁻¹)
    group)

omit [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace B] [IsTopologicalGroup B] in
private theorem act_mul (b c : B) (t : π.ker) : act π s (b * c) t = act π s b (act π s c t) := by
  apply Subtype.ext
  change s (b * c) * (t : A) * (s (b * c))⁻¹ = s b * (s c * t * (s c)⁻¹) * (s b)⁻¹
  rw [map_mul]
  group

omit [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace B] [IsTopologicalGroup B] in
private theorem act_one (t : π.ker) : act π s 1 t = t := by
  apply Subtype.ext
  change s 1 * (t : A) * (s 1)⁻¹ = t
  simp only [map_one, one_mul, inv_one, mul_one]

private def kernelComponent (a : A) : π.ker := ⟨a * (s (π a))⁻¹, by
  change π (a * (s (π a))⁻¹) = 1
  rw [map_mul, map_inv, hs, mul_inv_cancel]⟩

include hs in
omit [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace B] [IsTopologicalGroup B] in
private theorem kernelComponent_mul (a b : A) :
    kernelComponent π s hs (a * b) =
      kernelComponent π s hs a * act π s (π a) (kernelComponent π s hs b) := by
  apply Subtype.ext
  change (a * b) * (s (π (a * b)))⁻¹ =
    a * (s (π a))⁻¹ * (s (π a) * (b * (s (π b))⁻¹) * (s (π a))⁻¹)
  rw [map_mul π, map_mul s]
  group

variable {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

include hs in
omit [IsTopologicalGroup B] in
/-- Continuous homomorphisms on the kernel and section of a split exact
sequence extend when they respect conjugation at the two dense generators. -/
theorem exists_split_hom_on_generators
    (hπ : Continuous π) (cs : Continuous s)
    (b : B) (hb : DenseRange (fun n : ℤ => b ^ n))
    (t : π.ker) (ht : DenseRange (fun n : ℤ => t ^ n))
    (f : π.ker →* H) (cf : Continuous f) (k : B →* H) (ck : Continuous k)
    (hconj : f (act π s b t) = k b * f t * (k b)⁻¹) :
    ∃ F : A →* H, Continuous F ∧ F (s b) = k b ∧ F t.1 = f t := by
  let good : Subgroup B :=
    { carrier := {g | ∀ x : π.ker, f (act π s g x) = k g * f x * (k g)⁻¹}
      one_mem' := by intro x; rw [act_one, map_one, one_mul, inv_one, mul_one]
      mul_mem' := by
        intro g h hg hh x
        rw [act_mul, hg, hh, map_mul]
        group
      inv_mem' := by
        intro g hg x
        have he := hg (act π s g⁻¹ x)
        rw [← act_mul, mul_inv_cancel, act_one] at he
        change f (act π s g⁻¹ x) = k g⁻¹ * f x * (k g⁻¹)⁻¹
        rw [map_inv, he]
        group }
  have hgood_closed : IsClosed (good : Set B) := by
    have heq : (good : Set B) =
        ⋂ x : π.ker, {g | f (act π s g x) = k g * f x * (k g)⁻¹} := by
      ext g
      change (∀ x : π.ker, f (act π s g x) = k g * f x * (k g)⁻¹) ↔ _
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (cf.comp (((cs.mul continuous_const).mul cs.inv).subtype_mk _))
      ((ck.mul continuous_const).mul ck.inv)
  have hb_good : b ∈ good := by
    let fx := f.comp (act π s b)
    let kx := ((MulAut.conj (k b)).toMonoidHom).comp f
    have cfx : Continuous fx :=
      cf.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
    have ckx : Continuous kx := (continuous_const.mul cf).mul continuous_const
    have hxt : fx t = kx t := hconj
    have he : (fx : π.ker → H) = kx := ht.equalizer cfx ckx (by
      funext n
      change fx (t ^ n) = kx (t ^ n)
      rw [map_zpow, map_zpow, hxt])
    intro x
    exact congrFun he x
  have hgood (g : B) : g ∈ good :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact good.zpow_mem hb_good n) hgood_closed (hb g)
  let F : A →* H :=
    { toFun := fun a => f (kernelComponent π s hs a) * k (π a)
      map_one' := by
        have hm : kernelComponent π s hs 1 = 1 := by
          apply Subtype.ext
          change (1 : A) * (s (π 1))⁻¹ = 1
          simp only [map_one, inv_one, mul_one]
        rw [hm, map_one, map_one, map_one, mul_one]
      map_mul' := by
        intro a a'
        rw [kernelComponent_mul, map_mul f, hgood (π a) (kernelComponent π s hs a'), map_mul π, map_mul k]
        group }
  have cF : Continuous F := by
    exact (cf.comp ((continuous_id.mul (cs.comp hπ).inv).subtype_mk _)).mul (ck.comp hπ)
  refine ⟨F, cF, ?_, ?_⟩
  · have hm : kernelComponent π s hs (s b) = 1 := by
      apply Subtype.ext
      change s b * (s (π (s b)))⁻¹ = 1
      rw [hs, mul_inv_cancel]
    change f (kernelComponent π s hs (s b)) * k (π (s b)) = k b
    rw [hm, hs, map_one, one_mul]
  · have hπt : π t.1 = 1 := t.2
    have hm : kernelComponent π s hs t.1 = t := by
      apply Subtype.ext
      change t.1 * (s (π t.1))⁻¹ = t.1
      rw [hπt, map_one, inv_one, mul_one]
    change f (kernelComponent π s hs t.1) * k (π t.1) = f t
    rw [hm, hπt, map_one, mul_one]

include hs in
omit [IsTopologicalGroup B] in
/-- The Frobenius section and a dense inertia generator together
topologically generate the split group. -/
theorem split_generators (cs : Continuous s)
    (b : B) (hb : DenseRange (fun n : ℤ => b ^ n))
    (t : π.ker) (ht : DenseRange (fun n : ℤ => t ^ n)) :
    (Subgroup.closure ({s b, t.1} : Set A)).topologicalClosure = ⊤ := by
  let C := (Subgroup.closure ({s b, t.1} : Set A)).topologicalClosure
  have hc : IsClosed (C : Set A) := Subgroup.isClosed_topologicalClosure _
  have hs0 : s b ∈ C := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have ht0 : t.1 ∈ C := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have hs1 (x : B) : s x ∈ C := by
    apply closure_minimal _ (hc.preimage cs) (hb x)
    rintro _ ⟨n, rfl⟩
    change s (b ^ n) ∈ C
    rw [map_zpow]
    exact C.zpow_mem hs0 n
  have ht1 (x : π.ker) : x.1 ∈ C := by
    apply closure_minimal _ (hc.preimage continuous_subtype_val) (ht x)
    rintro _ ⟨n, rfl⟩
    exact C.zpow_mem ht0 n
  apply top_unique
  intro a _
  have hmem := C.mul_mem (ht1 (kernelComponent π s hs a)) (hs1 (π a))
  change a * (s (π a))⁻¹ * s (π a) ∈ C at hmem
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hmem


#print axioms exists_split_hom_on_generators
#print axioms split_generators

section Modification
variable {D C : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [CompactSpace C]
  [TotallyDisconnectedSpace C]
local notation "B₀" => Multiplicative ℤ̂
local notation "b₀" => Multiplicative.ofAdd (1 : ℤ̂)

theorem modifyUnramified433 (degree : D →* B₀) (cdeg : Continuous degree)
    (sec : B₀ →* D) (csec : Continuous sec) (hsec : Function.RightInverse sec degree)
    (t : degree.ker) (ht : DenseRange (fun n : ℤ => t ^ n))
    (P : D →* C) (cP : Continuous P) (Z : C) (hZ : Commute Z (P t.val)) :
    (Subgroup.closure ({sec b₀,t.val} : Set D)).topologicalClosure=⊤ ∧
    ∃ P' : D →* C, Continuous P' ∧ P' (sec b₀)=Z*P (sec b₀) ∧
      ∀ x : degree.ker, P' x.val=P x.val := by
  have hb : DenseRange (fun n : ℤ => b₀ ^ n) := markedToral_unramifiedGenerator433.dense
  refine ⟨split_generators degree sec hsec csec b₀ hb t ht,?_⟩
  let f := P.comp degree.ker.subtype
  have cf : Continuous f := cP.comp continuous_subtype_val
  have central (x : degree.ker) : Commute Z (f x) := by
    apply closure_minimal (s := Set.range (fun n : ℤ => t^n))
      (t := {y : degree.ker | Z*f y=f y*Z}) _ (isClosed_eq (continuous_const.mul cf) (cf.mul continuous_const)) (ht x)
    rintro _ ⟨n,rfl⟩
    change Z*f (t^n)=f (t^n)*Z
    rw [map_zpow]
    exact hZ.zpow_right n
  obtain ⟨k,ck,hk⟩ := markedToral_unramifiedPowers433 (Z*P (sec b₀))
  have conj : f (act degree sec b₀ t) = k b₀*f t*(k b₀)⁻¹ := by
    have hc := central (act degree sec b₀ t)
    change Z*P (sec b₀*t.val*(sec b₀)⁻¹) = P (sec b₀*t.val*(sec b₀)⁻¹)*Z at hc
    change P (sec b₀*t.val*(sec b₀)⁻¹)=k b₀*P t.val*(k b₀)⁻¹
    rw [hk]
    calc
      _ = Z*P (sec b₀*t.val*(sec b₀)⁻¹)*Z⁻¹ := by rw [hc, mul_inv_cancel_right]
      _ = _ := by rw [map_mul, map_mul, map_inv]; group
  obtain ⟨F,cF,hF,htF⟩ := exists_split_hom_on_generators degree sec hsec cdeg csec b₀ hb t ht f cf k ck conj
  refine ⟨F,cF,hF.trans hk,?_⟩
  let F₀ := F.comp degree.ker.subtype
  have e : (F₀ : degree.ker → C) = f := ht.equalizer (cF.comp continuous_subtype_val) cf (by
    funext n
    change F₀ (t^n)=f (t^n)
    rw [map_zpow, map_zpow, show F₀ t=f t from htF])
  exact congrFun e

#print axioms modifyUnramified433
end Modification

end LiftingAudit.MarkedToralSplit
