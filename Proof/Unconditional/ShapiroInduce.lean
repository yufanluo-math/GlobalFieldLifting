module

public import Unconditional.ShapiroCosets

@[expose] public section

noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {R : Type} [CommRing R]

namespace Cosets
variable (W : Cosets G H) (A : Action R H)

def action (g : G) : (W.X → A.M) →ₗ[R] (W.X → A.M) where
  toFun t x := A.act (W.u x g) (t (W.shift g x))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem action_one (t) : W.action A 1 t = t := by
  funext x
  change A.act _ (t _) = _
  rw [W.u_one,W.sh_one,map_one]
  rfl

theorem action_mul (g h t) : W.action A (g*h) t = W.action A g (W.action A h t) := by
  funext x
  change A.act (W.u x (g*h)) (t (W.shift (g*h) x)) =
    A.act _ (A.act _ (t (W.shift h (W.shift g x))))
  rw [W.u_mul,map_mul,W.sh_mul]
  rfl

def perm (g : G) : (W.X → A.M) ≃ₗ[R] (W.X → A.M) :=
  LinearEquiv.ofLinearMap (W.action A g) (W.action A g⁻¹)
    (LinearMap.ext (fun t => by
      change W.action A g (W.action A g⁻¹ t) = t
      rw [← W.action_mul,mul_inv_cancel,W.action_one]))
    (LinearMap.ext (fun t => by
      change W.action A g⁻¹ (W.action A g t) = t
      rw [← W.action_mul,inv_mul_cancel,W.action_one]))

variable [IsTopologicalGroup G]
def ind : Action R G where
  M := ModuleCat.of R (W.X → A.M)
  act := {
    toFun := W.perm A
    map_one' := LinearEquiv.ext (W.action_one A)
    map_mul' g h := LinearEquiv.ext (W.action_mul A g h) }
  lc t := by
    haveI := W.fin
    exact finite_pi (f:=fun g x => A.act (W.u x g) (t (W.shift g x)))
      (fun x => A.lc_action (W.cu x) ((W.lc_shift x).comp t))

theorem app (g) (t : (W.ind A).M) (x) :
    (W.ind A).act g t x = A.act (W.u x g) (t (W.shift g x)) := rfl

theorem ind_fin [Finite A.M] : Finite (W.ind A).M := by
  haveI := W.fin
  change Finite (W.X → A.M)
  infer_instance

theorem ind_kill (n : ℕ) (hk : ∀ t : A.M, n • t = 0) :
    ∀ t : (W.ind A).M, n • t = 0 :=
  fun t => funext fun x => hk (t x)

def ev : ((W.ind A).restrict W.i W.ci).Hom A where
  map := LinearMap.proj W.o
  equiv h t := by
    change A.act (W.u W.o (W.i h)) (t (W.shift (W.i h) W.o)) = A.act h (t W.o)
    rw [W.u_i,W.sh_i]

variable {A} {B D : Action R H}

def induce (a : A.Hom B) : (W.ind A).Hom (W.ind B) where
  map := {
    toFun t x := a.map (t x)
    map_add' _ _ := funext (fun _ => map_add a.map _ _)
    map_smul' _ _ := funext (fun _ => map_smul a.map _ _) }
  equiv g t := funext (fun x => a.equiv (W.u x g) (t (W.shift g x)))

theorem ind_exact {a : A.Hom B} {b : B.Hom D} (h : Action.Exact a b) :
    Action.Exact (W.induce a) (W.induce b) := by
  refine ⟨fun t s e => funext fun x => h.inj (congrFun e x),?_,?_⟩
  · intro t
    exact ⟨fun x => (h.onto (t x)).choose,funext (fun x => (h.onto (t x)).choose_spec)⟩
  · intro t
    constructor
    · intro he
      have k (x) := (h.exact (t x)).mp (congrFun he x)
      exact ⟨fun x => (k x).choose,funext fun x => (k x).choose_spec⟩
    · rintro ⟨s,rfl⟩
      exact funext fun x => h.zero (s x)

#print axioms ind_exact
end Cosets
end GlobalProof.FF.Shapiro
end
