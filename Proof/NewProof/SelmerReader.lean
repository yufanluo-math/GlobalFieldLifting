module

public import NewProof.SelmerMatrices
public import NewProof.LocalFamily
public import PrincipalAdicFullLiftContinuous433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Cocycle embeddings from the integral lattice of Section 9

One saturation assumption by the uniformizer gives injectivity at
every width. Integral matrix coboundaries give all trace-zero
coboundaries after reduction. No cohomological criterion is used.
-/
noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing Topology Filter
set_option maxRecDepth 8000

variable {R G n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [TopologicalSpace R] [Group G] [TopologicalSpace G]
  {π : R} {j r : ℕ} {σ : G →* GL n R} (Z : Local.Lattice π r σ)

lemma saturated_power (j : ℕ) (u : Local.Cochain G n R) (h : π ^ j • u ∈ Z.Z) : u ∈ Z.Z := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ',mul_smul] at h
    exact ih (Z.saturated _ h)

def integralValue (g : G) : Z.Z →ₗ[R] principalTraceZero n R where
  toFun z := ⟨z.val g,Z.trace z.val z.property g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The reduction into a specific set of coefficient coordinates. -/
structure Reader (Z : Local.Lattice π r σ) (j : ℕ) (M : Action R G) where
  i : n
  adic : IsAdic (principalAdicIdeal π)
  coord : TLayer n R π j ≃ₗ[R] M.M
  action : ∀ g X, M.act g (coord (layerProjection π j X)) =
    coord (layerProjection π j (traceZeroConjugation (σ g) X))

namespace Reader
variable {Z} {M : Action R G} (D : Reader Z j M)

def value (g : G) : Z.Z →ₗ[R] M.M :=
  D.coord.toLinearMap.comp ((layerProjection π j).comp (integralValue Z g))

lemma continuous (z : Z.Z) : IsLocallyConstant (fun g => D.value g z) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have eq : ∀ᶠ h in 𝓝 g, ∀ i k : n,
      principalAdicMk π j (z.val h i k) = principalAdicMk π j (z.val g i k) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro k
    exact ((commonError_adicMk_locallyConstant433 π D.adic j).comp_continuous
      ((Z.continuous z.val z.property).matrix_elem i k)).eventually_eq g
  filter_upwards [eq] with h he
  apply congrArg D.coord
  apply (matrixEquiv π j D.i).injective
  change matrixEquiv π j D.i (layerProjection π j (integralValue Z h z)) =
    matrixEquiv π j D.i (layerProjection π j (integralValue Z g z))
  rw [matrix_mk,matrix_mk]
  exact Subtype.ext (Matrix.ext he)

lemma crossed (z : Z.Z) (g h : G) :
    D.value (g*h) z = D.value g z + M.act g (D.value h z) := by
  change D.coord (layerProjection π j (integralValue Z (g*h) z)) =
    D.coord (layerProjection π j (integralValue Z g z)) +
      M.act g (D.coord (layerProjection π j (integralValue Z h z)))
  rw [D.action,← map_add,← map_add]
  exact congrArg (fun X => D.coord (layerProjection π j X))
    (Subtype.ext (Z.cocycle z.val z.property g h))

def reduce : Z.Z →ₗ[R] M.cycles where
  toFun z := ⟨fun g => D.value g z,D.continuous z,D.crossed z⟩
  map_add' _ _ := Subtype.ext (funext fun g => map_add (D.value g) _ _)
  map_smul' _ _ := Subtype.ext (funext fun g => map_smul (D.value g) _ _)

lemma kernel : D.reduce.ker = powerLattice (V := Z.Z) π j := by
  ext z
  constructor
  · intro hz
    have hv (g : G) : layerProjection π j (integralValue Z g z) = 0 := by
      apply D.coord.injective
      rw [map_zero]
      exact congrFun (congrArg Subtype.val (show D.reduce z = 0 from hz)) g
    choose w hw using fun g => (layerProjection_eq_zero_iff _ _ _).mp (hv g)
    let u : Local.Cochain G n R := fun g => (w g).val
    have hu : π ^ j • u = z.val := funext fun g => congrArg Subtype.val (hw g)
    have mem : u ∈ Z.Z := saturated_power Z j u (hu.symm ▸ z.property)
    exact ⟨⟨u,mem⟩,Subtype.ext hu⟩
  · rintro ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext g
    change D.coord (layerProjection π j (integralValue Z g (π ^ j • w))) = 0
    rw [map_smul,map_smul,layer_killed,map_zero]

def embed : PowerLayer (V := Z.Z) π j →ₗ[R] M.cycles :=
  (powerLattice π j).liftQ D.reduce D.kernel.ge

lemma embed_mk (z : Z.Z) : D.embed (layerProjection π j z) = D.reduce z := rfl

lemma injective : Function.Injective D.embed := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨z,rfl⟩ := layerProjection_surjective π j a
  rw [D.embed_mk] at ha
  have h : z ∈ D.reduce.ker := ha
  rw [D.kernel] at h
  exact (Submodule.Quotient.mk_eq_zero _).mpr h

lemma cobound : M.d.range ≤ D.embed.range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨X,rfl⟩ := D.coord.surjective x
  obtain ⟨B,rfl⟩ := layerProjection_surjective π j X
  let z : Z.Z := ⟨Local.matrixCobound σ (-B.val), Z.cobound _⟩
  refine ⟨layerProjection π j z,Subtype.ext (funext fun g => ?_)⟩
  have ez : integralValue Z g z = traceZeroConjugation (σ g) B - B := by
    apply Subtype.ext
    change -B.val - (σ g).val * -B.val * (σ g)⁻¹.val =
      (σ g).val * B.val * (σ g)⁻¹.val - B.val
    rw [Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add,add_comm,sub_eq_add_neg]
  change D.coord (layerProjection π j (integralValue Z g z)) =
    M.act g (D.coord (layerProjection π j B)) - D.coord (layerProjection π j B)
  rw [ez,map_sub,map_sub,D.action]

#print axioms injective
#print axioms cobound
end Reader
end NewProof.Selmer
