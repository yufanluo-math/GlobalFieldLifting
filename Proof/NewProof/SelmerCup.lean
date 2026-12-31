module

public import NewProof.SelmerSummand
public import NewProof.SelmerTameKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# From the local cup product to both tame-coordinate pairings

We use one invariant of continuous two-cochains, the ordinary
nondegeneracy on H¹ and vanishing of unramified cup products.
The tame scalar summand and its pairing are derived here.
-/

noncomputable section
namespace NewProof.Selmer

variable {R H A E : Type} [CommRing R] [Group H] [TopologicalSpace H]
  [AddCommGroup A] [Module R A] {I : Subgroup H} {p q k : ℕ}
  {T D : Action R H}

def CupFormula (ev : T.M → D.M → E) (inv : (H → H → E) → RationalCircle)
    (pair : Pairing R T.H1 D.H1 RationalCircle) : Prop :=
  ∀ x : T.cycles, ∀ y : D.cycles, pair.pair (T.cl x) (D.cl y) =
    inv (fun g h => ev (x.val g) (D.act g (y.val h)))

def UnramifiedCup (I : Subgroup H) (pair : Pairing R T.H1 D.H1 RationalCircle) : Prop :=
  ∀ x : T.cycles, ∀ y : D.cycles, (∀ g ∈ I, x.val g = 0) → (∀ g ∈ I, y.val g = 0) →
    pair.pair (T.cl x) (D.cl y) = 0

namespace Action

variable [IsTopologicalGroup H] (B : Presentation I p q)

theorem vanishing_on_inertia [Finite T.M]
    (hp : p.Prime) (triv : ∀ g x, T.act g x = x) (kill : ∀ x : T.M, p^k • x = 0)
    (x : T.cycles) (zero : x.val B.τ = 0) :
    ∀ g ∈ I, x.val g = 0 := by
  let f := T.tameHom triv x
  have exp : ∀ g ∈ I, f g ^ (p^k) = 1 := by
    intro g _
    change Multiplicative.ofAdd (x.val g) ^ (p^k) = 1
    rw [← ofAdd_nsmul,kill]
    rfl
  have tau : f B.τ = 1 := congrArg Multiplicative.ofAdd zero
  exact fun g hg => Multiplicative.ofAdd.injective
    (B.vanishes hp f (T.tameHom_lc triv x) (Set.toFinite _) (fun a _ b _ => map_mul f a b)
      exp tau g hg)

omit [IsTopologicalGroup H] in
lemma eval_endomorphism (triv : ∀ g x, T.act g x = x) (φ τ : H)
    (inj : Function.Injective (T.tameRead triv φ τ))
    (x x' : T.cycles) (f : T.M →ₗ[R] T.M)
    (e : T.tameRead triv φ τ (T.cl x') =
      (f (T.tameRead triv φ τ (T.cl x)).1,f (T.tameRead triv φ τ (T.cl x)).2)) :
    ∀ g, x'.val g = f (x.val g) := by
  let F : T.Hom T := ⟨f,fun g t => by rw [triv,triv]⟩
  have h : T.cl x' = T.cl (F.z x) := inj e
  intro g
  exact congrArg (T.eval g (triv g)) h

end Action

namespace SplitPair
variable {i : A →ₗ[R] T.M} {β : D.M →ₗ[R] A} (U : SplitPair i β)
  {ev : T.M → D.M → E} {inv : (H → H → E) → RationalCircle}
  {P : Pairing R T.H1 D.H1 RationalCircle} (cup : CupFormula ev inv P)
  (adj : ∀ x y, ev (U.primal x) y = ev x (U.dual y))
  (ht : ∀ g x, T.act g x = x) (hd : ∀ g y, D.act g y = y)

include cup adj in
lemma natural_of_cup (φ τ : H)
    (a : Function.Injective (T.tameRead ht φ τ)) (b : Function.Injective (D.tameRead hd φ τ)) :
    U.Natural P (T.tameRead ht φ τ) (D.tameRead hd φ τ) := by
  intro x x' y y' ha hb
  obtain ⟨x,rfl⟩ := T.d.range.mkQ_surjective x
  obtain ⟨x',rfl⟩ := T.d.range.mkQ_surjective x'
  obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective y
  obtain ⟨y',rfl⟩ := D.d.range.mkQ_surjective y'
  have hx := Action.eval_endomorphism ht φ τ a x x' U.primal ha
  have hy := Action.eval_endomorphism hd φ τ b y y' U.dual hb
  exact (cup x' y).trans ((congrArg inv (funext fun g => funext fun h => by
    rw [hx,hy,hd,hd,adj])).trans (cup x y').symm)

include cup adj in
def ofCup [IsTopologicalGroup H] [Finite T.M] [Finite D.M] (B : Presentation I p q)
    (hp : p.Prime) (tk : ∀ x : T.M, p^k • x = 0) (dk : ∀ x : D.M, p^k • x = 0)
    (a : Function.Bijective (T.tameRead ht B.φ B.τ)) (b : Function.Bijective (D.tameRead hd B.φ B.τ))
    (inj : Function.Injective P.pair.flip) (unram : UnramifiedCup I P) :
    LocalDuality P (T.tameRead ht B.φ B.τ) (D.tameRead hd B.φ B.τ) i β := by
  apply U.ofNatural a b inj _ (U.natural_of_cup cup adj ht hd _ _ a.1 b.1)
  intro x y hx hy
  obtain ⟨x,rfl⟩ := T.d.range.mkQ_surjective x
  obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective y
  exact unram x y (Action.vanishing_on_inertia B hp ht tk x hx)
    (Action.vanishing_on_inertia B hp hd dk y hy)

#print axioms ofCup
end SplitPair
end NewProof.Selmer
