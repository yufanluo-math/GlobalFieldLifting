module

public import NewProof.SelmerInertia
public import NewProof.SelmerTate
public import NewProof.SelmerDescent
public import NewProof.SelmerScalar

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# One-prime comparison on continuous first cohomology

A linear map from the old group is obtained by inflation. Its image
subject to the retained local tests is computed on the enlarged H¹.
The two identities used for the evaluation ideals are given on the
old groups, before inflation.
-/

noncomputable section
namespace NewProof.Selmer.Inflation
variable {R G H : Type} [CommRing R] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
  {Y : Action R G} {Z : Action R H} (D : Inflation Y Z)
  {p : ℕ} (I : Tame D.q p) {g : G} (φ : H) (hφ : D.q φ = g)
  (hg : ∀ x, Y.act g x = x)

omit [IsTopologicalGroup H] in
include hφ hg in
lemma frob_trivial (x : Z.M) : Z.act φ x = x := by
  obtain ⟨x,rfl⟩ := D.coeff.surjective x
  rw [← D.equiv,hφ,hg]

def localization : Z.H1 →ₗ[R] Z.M × Z.M :=
  (Z.eval φ (D.frob_trivial φ hφ hg)).prod (Z.eval I.τ (D.tame_trivial I))

lemma eval_frob (y : Y.H1) : (D.localization I φ hφ hg (D.infl y)).1 =
    D.coeff (Y.eval g hg y) := by
  obtain ⟨f,rfl⟩ := Y.d.range.mkQ_surjective y
  change D.coeff (f.val (D.q φ)) = D.coeff (f.val g)
  rw [hφ]

variable {X T : Type} [AddCommGroup X] [Module R X] [AddCommGroup T] [Module R T]
  [IsDomain R] [IsDiscreteValuationRing R] {π : R} {W C : ℕ}
  (alpha : T →ₗ[R] Coeff π W) {root : Coeff π W →ₗ[R] T} {beta : Z.M →ₗ[R] Coeff π W}
  (P : TamePairing root beta)
  (U : Submodule R X) (V : Submodule R Y.H1) (V' keep : Submodule R Z.H1)
  (loc : X →ₗ[R] T)

theorem comparison [Finite T] [Finite (Coeff π W)] [Finite Z.H1]
    (hπ : Irreducible π) (width : 2*C < W)
    (e : Z.M ≃ T) (split : Coeff π W →ₗ[R] T) (right : ∀ a, alpha (split a) = a)
    {k : ℕ} (exp : ∀ x : Z.M, p ^ k • x = 0)
    (old : V = keep.comap D.infl)
    (fresh : V' = keep ⊓ (perp P.tate (atTame alpha root)).comap (D.localization I φ hφ hg))
    (reciprocity : ∀ x ∈ U, ∀ y ∈ V', P.tate.pair (loc x,0) (D.localization I φ hφ hg y) = 0)
    {u v : ℕ} (hu : u ≤ C) (hv : v ≤ C)
    (imageT : U.map (alpha.comp loc) = layer π u ⊤)
    (imageD : V.map (beta.comp (D.coeff.toLinearMap.comp (Y.eval g hg))) = layer π v ⊤) :
    PrimeExtension π W C T RationalCircle U V V' ∧
    len R V' ≤ len R V - (W - u - v) ∧ len R V - (W-u-v) < len R V ∧
    len R V' + (W-u-v) ≤ len R V := by
  let tests := P.tests alpha (D.localization I φ hφ hg) keep e split right
  have h_old : V.map D.infl = tests.old := by
    rw [old, Submodule.map_comap_eq, D.image I exp, inf_comm]
    rfl
  have h_fresh : V' = tests.fresh := fresh
  have orth : ∀ x ∈ U, ∀ y ∈ tests.fresh, tests.frob y (loc x) = 0 := by
    rw [← h_fresh]
    exact reciprocity
  have im : tests.old.map tests.eval = layer π v ⊤ := by
    have square : tests.eval.comp D.infl = beta.comp (D.coeff.toLinearMap.comp (Y.eval g hg)) :=
      LinearMap.ext fun y => congrArg beta (D.eval_frob I φ hφ hg y)
    rw [← h_old,← Submodule.map_comp,square,imageD]
  refine ⟨⟨tests,D.infl,loc,D.injective,h_old,h_fresh,orth,u,hu,v,hv,imageT,im⟩,?_⟩
  obtain ⟨trace,balanced⟩ := balanced_duality (W := W) hπ (by omega)
  have lenV : len R V = len R tests.old := by
    rw [← h_old]
    exact congrArg ENat.toNat (Submodule.equivMapOfInjective D.infl D.injective V).length_eq
  rw [h_fresh,lenV]
  exact strict_drop hπ tests trace balanced U loc orth (u := u) (v := v) (by omega) imageT im

#print axioms comparison
end NewProof.Selmer.Inflation
