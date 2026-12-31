module

public import NewProof.MovingNumberTrace
public import NewProof.MovingNumberDescent
public import NewProof.MovingNumberCancel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Varying only Frobenius at the last prime

The split exactness assertion at arbitrary exponent follows
from compact duality by cancelling the last inertia evaluation.
-/
noncomputable section
attribute [local instance 2000] Submodule.module
namespace NewProof.Moving.Number
open Inertia Finset
set_option maxRecDepth 7700
set_option maxHeartbeats 280000
variable {G P B Γ I J : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  {S S' : Finset P} {r : B} [Fintype I] [Fintype J]
local notation "A" => ZMod m
local notation "U" => Row Γ A
variable {t : J → B} {T : I → B}
  (f : ∀ i, LocalHom X (T i) (Row Γ (ZMod m))) (a : LocalHom X r (Row Γ (ZMod m)))
  [DecidableEq P]
local notation "L" => listBranches t T r
local notation "Y" => (Test X σ χ (places X L))
variable {inv : Invariants X m}
  (sp : ∀ i, X.Split σ.ker (T i)) (sr : X.Split σ.ker r)
  (C : CompactTrace X σ (regular Γ m) χ inv (listBranches t T r))
variable [Finite Γ] [NeZero m] [Fact p.Prime]

omit [Fintype I] [Fintype J] [DecidableEq P] [Fact p.Prime] [Group Γ] in
lemma unramified_increment (free : UnramifiedFree X r) (u : U) :
    ∃ h : LocalHom X r U, (∀ g : X.decomp r, (g:G) ∈ X.inertia r → h.val g = 0) ∧
      h.val (atFrob X r) = u := by
  obtain ⟨f,lc,un,e⟩ := free.realize (Multiplicative U) (Multiplicative.ofAdd u)
  refine ⟨⟨fun x => (f x).toAdd,lc.comp Multiplicative.toAdd,?_⟩,?_,congrArg Multiplicative.toAdd e⟩
  · intro x y
    rw [map_mul]
    rfl
  · exact fun x hx => congrArg Multiplicative.toAdd (un x hx)

def add (a h : LocalHom X r U) : LocalHom X r U where
  val x := a.val x + h.val x
  lc := a.lc.add h.lc
  add x y := by rw [a.add,h.add]; abel

theorem increment (H : SplitCup.Facts X r p m (inv r)) (h : LocalHom X r U)
    (zero : h.val (atInertia X r) = 0) (η : Y) :
    C.pair 0 _ (cone f (add a h) sp sr) η =
      C.pair 0 _ (cone f a sp sr) η + η.val (X.τ r) (h.val (atFrob X r)) := by
  rw [trace f (add a h) sp sr C,trace f a sp sr C,add_assoc]
  have mixed := SplitCup.cup H sr η h (.inr (.inl zero))
  rw [split_cup sr,zero,map_zero,sub_zero] at mixed
  have eq : (fun x y : X.decomp r => η.val y ((add a h).val x)) =
      (fun x y : X.decomp r => η.val y (a.val x)) + (fun x y : X.decomp r => η.val y (h.val x)) :=
    funext fun _ => funext fun _ => map_add _ _ _
  rw [eq,map_add,mixed]

include sp sr C in
theorem adjust (H : SplitCup.Facts X r p m (inv r)) (free : UnramifiedFree X r)
    (ram : InertiaFacts X p S) (out : X.prime r ∉ S) (hm : ∃ k, m = p^k)
    (orth : ∀ ψ : DualTests X σ χ (places X t ∪ places X T),
      (∑ i, inv (T i) (fun x y => ψ.val y ((f i).val x))) +
      inv r (fun x y => ψ.val y (a.val x)) = 0) :
    ∃ b : LocalHom X r U, (∀ g : X.decomp r, (g:G) ∈ X.inertia r → b.val g = a.val g) ∧
      Inertia.Exact X σ (regular Γ m) L 0 (locals f b t) := by
  let : Finite Y := C.finite
  let e := C.pair 0 _ (cone f a sp sr)
  have vanishes (η : Y) (he : evaluation X σ χ (places X L) r η = 0) : e η = 0 := by
    obtain ⟨ψ,hψ⟩ := descends ram out sr hm η he
    rw [show e η = _ from trace f a sp sr C η,← hψ]
    exact orth ψ
  obtain ⟨u,hu⟩ := cancel _ e vanishes
  obtain ⟨h,un,hf⟩ := unramified_increment free u
  refine ⟨add a h,fun g hg => (congrArg (a.val g + ·) (un g hg)).trans (add_zero _),
    C.injective 0 _ (cone f (add a h) sp sr) ?_⟩
  intro η
  rw [increment f a sp sr C H h (un _ (X.τmem r)),hf]
  exact hu η

#print axioms adjust
end NewProof.Moving.Number
