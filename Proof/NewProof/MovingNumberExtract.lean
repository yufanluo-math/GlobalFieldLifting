module

public import NewProof.MovingNumberCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reading off the crossed homomorphism

One tuple representative suffices on the original support because
a local coboundary remains one after changing prolongation.
-/
noncomputable section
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

theorem extract (dc : Conjugate X) (sp : ∀ i, X.Split σ.ker (T i)) (sr : X.Split σ.ker r)
    (ex : Inertia.Exact X σ (regular Γ m) L 0 (locals f a t)) :
    ∃ d : G → U, Crossed σ d ∧ LocallyTrivial X σ (places X t) d ∧
      Unram X (insert (X.prime r) (places X t ∪ places X T)) d ∧
      (∀ i, ∀ x : X.decomp (T i), d x = (f i).val x) ∧
      ∀ x : X.decomp r, d x = a.val x := by
  obtain ⟨z,k,lc,supp,dz,db⟩ := ex
  let d := fun g => -z g
  have hd : Crossed σ d := by
    refine ⟨lc.comp Neg.neg,?_⟩
    intro g h
    have e : 0 = reg (σ g) (z h) - z (g*h) + z g := dz g h
    have eq : z (g*h) = z g + reg (σ g) (z h) := by
      rw [add_comm,← add_sub_assoc,eq_comm,sub_eq_zero] at e
      exact e.symm
    unfold d
    rw [eq,map_neg]
    abel
  refine ⟨d,hd,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,_,e⟩ := mem_image.mp hu
    refine conjugate_cobound dc (r := t j) e.symm hd ⟨k (.inl j),fun g hg => ?_⟩
    have h : 0 = d g - (reg (σ g) (k (.inl j)) - k (.inl j)) := db (.inl j) ⟨g,hg⟩
    exact sub_eq_zero.mp h.symm
  · intro b hb g hg
    rw [← list_places] at hb
    have h := supp b hb g hg 1
    rw [one_mul] at h
    exact (congrArg Neg.neg h).trans hd.one
  · intro i x
    let b : J ⊕ I ⊕ Unit := .inr (.inl i)
    have h : (f i).val x = d x - (reg (σ x) (k b) - k b) := db b x
    rw [show σ x = 1 from sp i x.property,reg_one,sub_self,sub_zero] at h
    exact h.symm
  · intro x
    let b : J ⊕ I ⊕ Unit := .inr (.inr ())
    have h : a.val x = d x - (reg (σ x) (k b) - k b) := db b x
    rw [show σ x = 1 from sr x.property,reg_one,sub_self,sub_zero] at h
    exact h.symm

#print axioms extract
end NewProof.Moving.Number
