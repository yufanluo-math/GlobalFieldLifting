module

public import NewProof.MovingNumberExtension
public import NewProof.TemporaryLiterature

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Vanishing of inflated degree-two classes

Only the free procyclic universal property for finite discrete groups
is needed. The coefficient character need not be trivial on Frobenius.
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia
set_option maxRecDepth 6000
set_option maxHeartbeats 280000
variable {G P B : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {m : ℕ} {ε : G →* (ZMod m)ˣ} {inv : Invariants X m} {Sa : Finset P}


def InertialNormal (X : Sites G P B) (r : B) : Prop :=
  ∀ a : X.decomp r, (a:G) ∈ X.inertia r → ∀ x : X.decomp r, (↑(x⁻¹*a*x) : G) ∈ X.inertia r

variable [IsTopologicalGroup G] [CompactSpace (X.decomp r)] [NeZero m]

theorem unram_normalized (fr : UnramifiedFree X r) (n : InertialNormal X r)
    (ψ : X.decomp r →* (ZMod m)ˣ) (he : IsLocallyConstant ψ)
    (eu : ∀ a : X.decomp r, (a:G) ∈ X.inertia r → ψ a = 1)
    (c : X.decomp r → X.decomp r → ZMod m) (lc : IsLocallyConstant (Function.uncurry c))
    (hu : UnramLocal₂ X r c) (h : Normalized ψ c) :
    ∃ z : X.decomp r → ZMod m, IsLocallyConstant z ∧
      ∀ x y, z (x*y) = z x + (ψ x).val * z y + c x y := by
  obtain ⟨Q,_,_,f,e,d,hf,hd,ef,df,ker⟩ := descend he lc h
  have fu : ∀ a : X.decomp r, (a:G) ∈ X.inertia r → f a = 1 :=
    fun a ha => ker a (mem_stabilizer (fun g : X.decomp r => (g:G) ∈ X.inertia r)
      n eu hu a ha)
  obtain ⟨g,hg,gu,gf⟩ := fr.realize (Extension hd) ⟨f (atFrob X r),0⟩
  let π := Extension.proj hd
  have πg : π.comp g = f := fr.unique Q _ _ (hg.comp π) hf
    (fun x hx => by rw [MonoidHom.comp_apply,gu x hx,map_one]) fu
    (by rw [MonoidHom.comp_apply,gf]; rfl)
  have proj (x : X.decomp r) : (g x).base = f x := DFunLike.congr_fun πg x
  refine ⟨fun x => (g x).coord,hg.comp Extension.coord,?_⟩
  intro x y
  dsimp only
  rw [map_mul]
  change (g x).coord + (e (g x).base).val * (g y).coord + d (g x).base (g y).base = _
  rw [proj,proj,ef,df]

theorem unram_invariant (fr : UnramifiedFree X r) (n : InertialNormal X r)
    (boundary : Temporary.BoundaryLaw X ε inv) (sp : X.Split ε.ker r) :
    UnramifiedInvariant X r inv := by
  intro w lc hu closed
  let c := fun x y => w x y - w 1 1
  have h : Normalized (1 : X.decomp r →* (ZMod m)ˣ) c := by
    constructor
    · intro y
      simpa only [one_mul,sub_self,zero_add,c] using closed 1 1 y
    · intro x
      simpa only [one_mul,mul_one,sub_add_cancel,c,neg_sub,neg_zero] using congrArg Neg.neg (closed x 1 1)
    · intro x y z
      change w x y - w 1 1 + (w (x*y) z - w 1 1) =
        1 * (w y z - w 1 1) + (w x (y*z) - w 1 1)
      rw [one_mul,show w x y = w y z - w (x*y) z + w x (y*z) from
        (sub_eq_zero.mp (closed x y z)).symm]
      abel
  have hc : IsLocallyConstant (Function.uncurry c) := lc.comp (fun a => a - w 1 1)
  have uc : UnramLocal₂ X r c := by
    intro a ha x y
    simp only [c,(hu a ha x y).1,(hu a ha x y).2,and_self]
  obtain ⟨z,hz,e⟩ := unram_normalized fr n _ IsLocallyConstant.one (fun _ _ => rfl) c hc uc h
  let f := fun x => w 1 1 - z x
  have b := boundary r f (hz.comp (fun a => w 1 1 - a))
  convert b using 2
  funext x y
  have ex : (ε x).val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp (sp x.property))
  change w x y = (ε x).val * (w 1 1 - z y) - (w 1 1 - z (x*y)) + (w 1 1 - z x)
  rw [ex,one_mul,e]
  change w x y = w 1 1 - z y - (w 1 1 - (z x + 1 * z y + (w x y - w 1 1))) + (w 1 1 - z x)
  rw [one_mul]
  abel

#print axioms unram_normalized
#print axioms unram_invariant
end NewProof.Moving.Number
