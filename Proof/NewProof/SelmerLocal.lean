module

public import NewProof.SelmerLength

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local conditions and their pullbacks

The coefficient inclusion on first cohomology need not be injective.
The argument uses injectivity on cocycles and the presence of all
coboundaries in the permitted cocycles. No such hypothesis on dual
cocycles is used.
-/

noncomputable section
namespace NewProof.Selmer
open LinearMap
variable {R : Type*} [CommRing R]
  {X Y Z A B C Q : Type*} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup Q]

/-- Primal pullback. X,Y,Z are ambient cocycle modules at the lower,
combined and complementary lengths. The equality of submodules in Y
expresses exactness of the permitted cocycles in the middle. -/
theorem primal_comap (L : Submodule R X) (M : Submodule R Y)
    (i : X →ₗ[R] Y) (r : Y →ₗ[R] Z) (h : A →ₗ[R] B)
    (q : X →ₗ[R] A) (q' : Y →ₗ[R] B)
    (surj : Function.Surjective q) (inj : Function.Injective i)
    (square : ∀ x, q' (i x) = h (q x))
    (complex : ∀ x, r (i x) = 0)
    (exactZ : L.map i = M ⊓ r.ker) (cobound : q'.ker ≤ M) :
    L.map q = (M.map q').comap h := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hm : i x ∈ L.map i := ⟨x, hx, rfl⟩
    rw [exactZ] at hm
    exact ⟨i x, hm.1, square x⟩
  · obtain ⟨x, rfl⟩ := surj a
    rintro ⟨y, hy, he⟩
    have hz : i x - y ∈ q'.ker := by
      change q' (i x - y) = 0
      rw [map_sub, square, he, sub_self]
    have hmem : i x ∈ M := by
      simpa using M.add_mem (cobound hz) hy
    have hmap : i x ∈ L.map i := by
      rw [exactZ]
      exact ⟨hmem, complex x⟩
    obtain ⟨w, hw, hwx⟩ := hmap
    exact ⟨w, hw, congrArg q (inj hwx)⟩

/-- Reduction on permitted classes is onto because it is so on the
permitted cocycles. -/
theorem primal_image (L : Submodule R X) (M : Submodule R Y)
    (r : Y →ₗ[R] X) (h : B →ₗ[R] A)
    (q : X →ₗ[R] A) (q' : Y →ₗ[R] B)
    (square : ∀ y, q (r y) = h (q' y)) (onto : M.map r = L) :
    (M.map q').map h = L.map q := by
  have comm : h.comp q' = q.comp r := LinearMap.ext fun y => (square y).symm
  rw [← Submodule.map_comp, comm, Submodule.map_comp, onto]

/-- The target of the pairing needs no action of R. -/
structure Pairing (R X A Q : Type*) [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A] [AddCommGroup Q] where
  pair : X →+ A →+ Q
  balanced : ∀ (r : R) x a, pair x (r • a) = pair (r • x) a

def perp (t : Pairing R X A Q) (L : Submodule R X) : Submodule R A where
  carrier := {a | ∀ x ∈ L, t.pair x a = 0}
  zero_mem' x _ := map_zero _
  add_mem' ha hb x hx := by rw [map_add, ha x hx, hb x hx, zero_add]
  smul_mem' r a ha x hx := by rw [t.balanced, ha _ (L.smul_mem r hx)]

/-- Transposition of reduction gives the dual pullback. -/
theorem dual_comap (t : Pairing R X A Q) (s : Pairing R Y B Q)
    (L : Submodule R X) (M : Submodule R Y)
    (r : Y →ₗ[R] X) (i : A →ₗ[R] B)
    (adj : ∀ y a, s.pair y (i a) = t.pair (r y) a)
    (onto : M.map r = L) :
    perp t L = (perp s M).comap i := by
  rw [← onto]
  ext a
  change (∀ x ∈ M.map r, t.pair x a = 0) ↔ ∀ y ∈ M, s.pair y (i a) = 0
  constructor
  · intro ha y hy
    rw [adj]
    exact ha (r y) ⟨y, hy, rfl⟩
  · rintro ha _ ⟨y, hy, rfl⟩
    rw [← adj]
    exact ha y hy

/-- Transposition of inclusion gives preservation under dual reduction. -/
theorem dual_reduction (t : Pairing R X A Q) (s : Pairing R Y B Q)
    (L : Submodule R X) (M : Submodule R Y)
    (i : X →ₗ[R] Y) (r : B →ₗ[R] A)
    (adj : ∀ x b, t.pair x (r b) = s.pair (i x) b)
    (pull : L = M.comap i) :
    perp s M ≤ (perp t L).comap r := by
  intro b hb x hx
  rw [adj]
  rw [pull] at hx
  exact hb _ hx

section Global
variable {V : Type*} {P D : V → Type*}
  [∀ v, AddCommGroup (P v)] [∀ v, Module R (P v)]
  [∀ v, AddCommGroup (D v)] [∀ v, Module R (D v)]

/-- Submodule cut out by a family of local conditions. -/
def selmer (res : ∀ v, X →ₗ[R] P v) (L : ∀ v, Submodule R (P v)) :
    Submodule R X where
  carrier := {x | ∀ v, res v x ∈ L v}
  zero_mem' v := by rw [map_zero]; exact (L v).zero_mem
  add_mem' hx hy v := by rw [map_add]; exact (L v).add_mem (hx v) (hy v)
  smul_mem' r _ hx v := by rw [map_smul]; exact (L v).smul_mem r (hx v)

theorem selmer_comap (res : ∀ v, X →ₗ[R] P v) (res' : ∀ v, Y →ₗ[R] D v)
    (L : ∀ v, Submodule R (P v)) (M : ∀ v, Submodule R (D v))
    (i : X →ₗ[R] Y) (j : ∀ v, P v →ₗ[R] D v)
    (square : ∀ v x, res' v (i x) = j v (res v x))
    (pull : ∀ v, L v = (M v).comap (j v)) :
    selmer res L = (selmer res' M).comap i := by
  ext x
  change (∀ v, res v x ∈ L v) ↔ (∀ v, res' v (i x) ∈ M v)
  simp only [pull, Submodule.mem_comap, square]

/-- All connecting classes automatically satisfy every local condition.
The same pullback recovers the entire kernel of reduction. -/
lemma restricted_segment (F : Submodule R X) (G : Submodule R Y)
    (δ : A →ₗ[R] X) (i : X →ₗ[R] Y) (r : Y →ₗ[R] Z)
    (di : Function.Exact δ i) (ir : Function.Exact i r) (pull : F = G.comap i) :
    δ.range ≤ F ∧ F.map i = G ⊓ r.ker := by
  rw [pull, Submodule.map_comap_eq, ← LinearMap.exact_iff.mp di, LinearMap.exact_iff.mp ir]
  refine ⟨?_, inf_comm _ _⟩
  intro x hx
  change i x ∈ G
  rw [show i x = 0 from hx]
  exact G.zero_mem
end Global

#print axioms primal_comap
#print axioms primal_image
#print axioms dual_comap
#print axioms dual_reduction
#print axioms selmer_comap
#print axioms restricted_segment
end NewProof.Selmer
