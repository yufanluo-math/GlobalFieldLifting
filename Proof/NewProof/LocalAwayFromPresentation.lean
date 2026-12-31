module

public import NewProof.LocalOpenTame
public import NewProof.SelmerNumberPrimary
public import NewProof.TowerCommon

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A single usual tame presentation away from p supplies all open
stabilizer presentations needed for the local lifting theorem. -/
noncomputable section
namespace NewProof.Local.Orientation
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {M : Orientation K}

theorem away (D : M.Presentations p) (hw : ∀ v h j, (D v h j).W.Normal) :
    NewProof.Number.Away K p := by
  let B := Selmer.Number.primary D hw
  intro v hv
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  let : (B.P v hv).Normal := B.normal v hv
  exact ⟨B.P v hv,B.normal v hv,(B.tame v hv).tameData (norm_coprime v hv) (B.prime v hv)⟩

#print axioms away
end NewProof.Local.Orientation
