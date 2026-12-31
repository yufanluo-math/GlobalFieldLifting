module

public import NewProof.MovingNumberExact
public import NewProof.MovingStart

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Arithmetic inputs for regular-module moving

The scalar local facts and compact duality are the same ones as for
temporary support removal. The Brauer reciprocity law is for the
actual scalar character only, at arbitrary exponent.
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia Finset
set_option maxRecDepth 7700
set_option maxHeartbeats 280000

variable {G P B Γ : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  {Sa S : Finset P} {inv : Invariants X m} {ε : G →* (ZMod m)ˣ}

def enlargeBrauer (br : BrauerInput X ε Sa) (hs : Sa ⊆ S) :
    BrauerInput X ε S where
  inv := br.inv
  localZero := br.localZero
  globalSum := br.globalSum
  unramified c hc r hr := br.unramified c hc r (fun e => hr (hs e))

variable [DecidableEq P]
structure Data (X : Sites G P B) (Sa : Finset P) (ε : G →* (ZMod m)ˣ)
    (inv : Invariants X m) : Prop where
  scalar : Temporary.ScalarTheory X Sa ε inv
  compact : Temporary.CompactDuality X Sa ε inv
  brauer : Nonempty (BrauerInput X ε Sa)

variable [Fact p.Prime] [Finite Γ] [NeZero m]

theorem Data.arithmeticAt (ar : Data X Sa ε inv) (hs : Sa ⊆ S)
    (onto : Function.Surjective σ) (lc : IsLocallyConstant σ) (sup : X.Supported S σ)
    (he : χ.comp σ = ε) (hm : ∃ k, m = p^k)
    (cover : Function.Surjective X.prime) (dc : Conjugate X) (cheb : Chebotarev X)
    (frob : ∀ r, X.prime r ∉ S → σ (X.φ r) = 1 → X.Split σ.ker r)
    (ram : InertiaFacts X p S) (free : ∀ r, X.prime r ∉ S → UnramifiedFree X r)
    (localInput : ∀ r, X.prime r ∉ S → X.Split σ.ker r → ∃ q,
      (∃ a, q = 1 + m * a) ∧ TameRelation X p r q ∧ Nonempty (Mixed.PrimeData X r p q) ∧
        (q : ZMod m) = 1 ∧ (m = p → p = 2 → (q : ZMod 4) = 1)) :
    ArithmeticAt X σ χ p S := by
  refine ⟨?_,ram⟩
  intro T sub
  have ht : Sa ⊆ T := hs.trans sub
  have wsp : X.Supported T σ := fun b hb => sup b (fun e => hb (sub e))
  have splitχ (r : B) (sr : X.Split σ.ker r) : X.Split ε.ker r := by
    rw [← he]
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,show σ g = 1 from sr hg,map_one]
  have H : ∀ r, X.prime r ∉ T → X.Split σ.ker r → SplitCup.Facts X r p m (inv r) := by
    intro r out sr
    apply Classical.choice
    obtain ⟨q,_,_,⟨pt⟩,hq,h4⟩ := localInput r (fun e => out (sub e)) sr
    exact ar.scalar.split (fun e => out (ht e)) (splitχ r sr) pt hm hq h4
  obtain ⟨br⟩ := ar.brauer
  have br' : BrauerInput X (χ.comp σ) T := by
    rw [he]
    exact enlargeBrauer br ht
  refine ⟨⟨onto,lc,wsp,cover,cheb,fun r out => frob r (fun e => out (sub e)),?_,br',
    finite_tests ar.compact ht lc he wsp cover,SplitCup.pairing inv H χ,
    split_exact ar.compact ht lc he wsp H cover dc (fun r out => free r (fun e => out (sub e)))
      (ram.mono sub) hm⟩⟩
  intro r out sr
  obtain ⟨q,hq,rel,_⟩ := localInput r (fun e => out (sub e)) sr
  exact ⟨q,hq,rel⟩

#print axioms Data.arithmeticAt
end NewProof.Moving.Number
