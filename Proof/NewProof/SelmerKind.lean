module

public import NewProof.LocalPlaceNorm
public import NewProof.SelmerWiles

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local rank parameters of a number field

The local degree is the product of the ramification index and
residue degree over the ring of integers of the rationals. The
multiplicities of the two signs at real places are retained
separately.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain NewProof.Local
variable {K : Type} [Field K] [NumberField K]

def localDegree (v : FinPlace K) : ℕ :=
  v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg (𝓞 ℚ)

open scoped Classical in
def kind (p : ℕ) (plus minus : InfinitePlace K → ℕ) : Place K → PlaceKind
  | .inl v => if Above p v then .padic (localDegree v) else .finiteAway
  | .inr w => if w.IsReal then .real (plus w) (minus w) else .complex

variable {p : ℕ} (plus minus : InfinitePlace K → ℕ)

theorem kind_above (v : FinPlace K) (hv : Above p v) :
    kind p plus minus (.inl v) = .padic (localDegree v) := by simp [kind,hv]

theorem kind_away (v : FinPlace K) (hv : ¬ Above p v) :
    kind p plus minus (.inl v) = .finiteAway := by simp [kind,hv]

theorem kind_real (p : ℕ) (w : InfinitePlace K) (hw : w.IsReal) :
    kind p plus minus (.inr w) = .real (plus w) (minus w) := by simp [kind,hw]

theorem kind_complex (p : ℕ) (w : InfinitePlace K) (hw : w.IsComplex) :
    kind p plus minus (.inr w) = .complex := by
  have hn : ¬ w.IsReal := fun h => by
    have a := (closure_degree w).1 h
    have b := (closure_degree w).2 hw
    omega
  simp [kind,hn]

#print axioms kind
end NewProof.Selmer.Number
