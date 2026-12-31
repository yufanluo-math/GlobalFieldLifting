module

public import MarkedBufferedTower

@[expose] public section


/-! In the fixed-support iteration of 10.4 only marked stages on the
original seed's fixed congruence class need a buffered successor.
Agreement at the single protected depth gives all smaller windows. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option hygiene false
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
variable {O I G : Type*} [CommRing O] [Fintype I] [DecidableEq I] [Group G]
variable (J : Ideal O)

def bufferedMatrixDrop433 {m n : ℕ} (h : m≤n) : GL I (O ⧸ J^n) →* GL I (O ⧸ J^m) :=
  GeneralLinearGroup.map (Ideal.Quotient.factorPow J h)

theorem bufferedMatrixDrop433_comp {i j k : ℕ} (ij : i≤j) (jk : j≤k) (X : GL I (O ⧸ J^k)) :
    bufferedMatrixDrop433 J ij (bufferedMatrixDrop433 J jk X)=bufferedMatrixDrop433 J (ij.trans jk) X := by
  apply Units.ext
  ext a b
  change Ideal.Quotient.factorPow J ij (Ideal.Quotient.factorPow J jk (X.val a b))=_
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (X.val a b)
  change Ideal.Quotient.factorPow J ij (Ideal.Quotient.factorPow J jk (X.val a b))=Ideal.Quotient.factorPow J (ij.trans jk) (X.val a b)
  rw [←hy]
  rfl

theorem bufferedMatrixStepBelow433 {a m n : ℕ} (am : a≤m) (an : a≤n)
    (X : GL I (O ⧸ J^m)) (Y : GL I (O ⧸ J^n))
    (eqn : bufferedMatrixDrop433 J am X=bufferedMatrixDrop433 J an Y) {r : ℕ} (ra : r≤a) :
    bufferedMatrixDrop433 J (ra.trans am) X=bufferedMatrixDrop433 J (ra.trans an) Y := by
  rw [←bufferedMatrixDrop433_comp J ra am,←bufferedMatrixDrop433_comp J ra an,eqn]

variable [TopologicalSpace G] {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
  (loc : ∀ v, L v →* G) (family : ∀ v, Set (L v →* GL I O)) (δ : G →* Oˣ)
local notation "Layer" => MarkedBufferedLayer J loc family δ
variable (N b : ℕ) (seed : Layer (N+0))

def bufferedAgreesWithSeed433 (s : ℕ) (P : Layer (N+s)) : Prop :=
  ∀ g : G, bufferedMatrixDrop433 J (show N-b≤N+s by omega) (P.val g)=
    bufferedMatrixDrop433 J (show N-b≤N+0 by omega) (seed.val g)

def bufferedGivesNext433 (s : ℕ) (P : Layer (N+s)) (Q : Layer (N+(s+1))) : Prop :=
  ∀ g : G, bufferedMatrixDrop433 J (show N+s-b≤N+(s+1) by omega) (Q.val g)=
    bufferedMatrixDrop433 J (show N+s-b≤N+s by omega) (P.val g)

variable (step : ∀ s (P : Layer (N+s)), bufferedAgreesWithSeed433 J loc family δ N b seed s P →
  ∃ Q : Layer (N+(s+1)), bufferedGivesNext433 J loc family δ N b s P Q)

include step in
theorem bufferedFixedSeedTower433 :
    ∃ T : (s : ℕ) → Layer (N+s), T 0=seed ∧
      (∀ s, bufferedAgreesWithSeed433 J loc family δ N b seed s (T s)) ∧
      ∀ s, bufferedGivesNext433 J loc family δ N b s (T s) (T (s+1)) := by
  let S (s : ℕ) := {P : Layer (N+s) // bufferedAgreesWithSeed433 J loc family δ N b seed s P}
  have next (s : ℕ) (P : S s) : ∃ Q : S (s+1), bufferedGivesNext433 J loc family δ N b s P.val Q.val := by
    obtain ⟨Q,hQ⟩ := step s P.val P.property
    refine ⟨⟨Q,fun g => ?_⟩,hQ⟩
    exact (bufferedMatrixStepBelow433 J _ _ _ _ (hQ g) (show N-b≤N+s-b by omega)).trans (P.property g)
  let t : (s : ℕ) → S s := fun s => Nat.rec (motive := S) ⟨seed,fun _ => rfl⟩
    (fun j P => Classical.choose (next j P)) s
  exact ⟨fun s => (t s).val,rfl,fun s => (t s).property,fun s => Classical.choose_spec (next s (t s))⟩

#print axioms bufferedMatrixDrop433_comp
#print axioms bufferedMatrixStepBelow433
#print axioms bufferedFixedSeedTower433
end LiftingAudit
end
