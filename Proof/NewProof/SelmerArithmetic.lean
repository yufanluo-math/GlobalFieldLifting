module

public import NewProof.SelmerLevel
public import NewProof.SelmerSharedSystem

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Both finite coefficient systems read from one joint image. -/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing Diagonal
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
  (π : R) (N L : ℕ)

def matrixAt (j : ℕ) : ↥(Image δ J π N L) →* GL n (Coeff π j) :=
  if h : j ≤ N then (GeneralLinearGroup.map (trunc π h)).comp
    ((MonoidHom.fst _ _).comp (Image δ J π N L).subtype)
  else 1

def unitAt (j : ℕ) : ↥(Image δ J π N L) →* (Coeff π j)ˣ :=
  if h : j ≤ L then (Units.map (trunc π h).toMonoidHom).comp
    ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (Image δ J π N L).subtype))
  else 1

abbrev primalAt (i : n) (j : ℕ) : ↥(Image δ J π N L) →* GL (Idx i) (Coeff π j) :=
  (integralTraceZeroMatrixAction i).comp (matrixAt δ J π N L j)

abbrev dualAt (i : n) (j : ℕ) : ↥(Image δ J π N L) →* GL (Idx i) (Coeff π j) :=
  twist (unitAt δ J π N L j) ((action i).comp (matrixAt δ J π N L j))

variable {N L}

lemma matrix_read {j : ℕ} (h : j ≤ N) (g : ↥(group δ J)) :
    matrixAt δ J π N L j (right δ J π N L g) =
      GeneralLinearGroup.map (principalAdicMk π j) (mat δ J g) := by
  rw [matrixAt,dif_pos h]
  change GeneralLinearGroup.map (trunc π h)
    (GeneralLinearGroup.map (principalAdicMk π N) (mat δ J g)) = _
  rw [← MonoidHom.comp_apply,← GeneralLinearGroup.map_comp]
  rfl

lemma unit_read {j : ℕ} (h : j ≤ L) (g : ↥(group δ J)) :
    unitAt δ J π N L j (right δ J π N L g) =
      Units.map (principalAdicMk π j) (multiplier δ J g) := by
  rw [unitAt,dif_pos h]
  rfl

lemma primal_read (i : n) {j : ℕ} (h : j ≤ N) (g : ↥(group δ J)) :
    primalAt δ J π N L i j (right δ J π N L g) =
      GeneralLinearGroup.map (principalAdicMk π j) (primal δ J i g) := by
  rw [primalAt,primal,MonoidHom.comp_apply,MonoidHom.comp_apply,
    integralTraceZeroMatrixAction_map,matrix_read δ J π h]

lemma dual_read (i : n) {j : ℕ} (h : j ≤ N) (l : j ≤ L) (g : ↥(group δ J)) :
    dualAt δ J π N L i j (right δ J π N L g) =
      GeneralLinearGroup.map (principalAdicMk π j) (dual δ J i g) := by
  change GeneralLinearGroup.scalar _ (unitAt _ _ _ _ _ _ _) *
    action i (matrixAt δ J π N L j (right δ J π N L g)) =
    GeneralLinearGroup.map (principalAdicMk π j)
      (GeneralLinearGroup.scalar _ (multiplier δ J g) * action i (mat δ J g))
  rw [map_mul,GeneralLinearGroup.map_scalar,action_map,matrix_read δ J π h,unit_read δ J π l]

variable {π} [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {W : ℕ} (i : n)
  (ha : IsAdic (Ideal.span {π} : Ideal R))
  (hp : Continuous (algebraMap ℤ_[p] R))
  (width : 2 ≤ W) (size : 2*W-1 ≤ N) (cyclo : 2*W-1 ≤ L)

def primalShared (L : ℕ) : Shared (right δ J π N L) (primal δ J i) π W where
  width := width
  onto := right_onto _ _ _ _ _
  lc := right_lc _ _ ha hp _ _
  matrix := primalAt δ J π N L i
  read _ h := primal_read δ J π i (h.trans size)

def dualShared : Shared (right δ J π N L) (dual δ J i) π W where
  width := width
  onto := right_onto _ _ _ _ _
  lc := right_lc _ _ ha hp _ _
  matrix := dualAt δ J π N L i
  read _ h := dual_read δ J π i (h.trans size) (h.trans cyclo)

#print axioms primalShared
#print axioms dualShared
end NewProof.Selmer.Triples
