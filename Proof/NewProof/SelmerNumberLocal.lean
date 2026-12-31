module

public import NewProof.SelmerScalarTate
public import NewProof.SelmerPlaces
public import NewProof.LocalCyclotomic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The Tate pairing at the places of a number field

The twist on a conjugated local map is still the ordinary cyclotomic
character. Vanishing for classes zero on inertia follows from the free
unramified quotient, without assumptions on ramification of the module.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField NewProof.Local Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 65000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S₀ S : Finset (Place K)}
  (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)


abbrev twist (p : ℕ) [Fact p.Prime] (v : Place K) : GroupAt v →* ℤ_[p]ˣ :=
  (cyclotomic K Ω p).comp ((places u l).loc v)

abbrev scalarAt (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] :=
  ∀ v : Place K, Gal(Ω/K) → (GroupAt v → GroupAt v → RationalCircle) → RationalCircle

variable {χ : (places u l).group S →* ℤ_[p]ˣ} (f : Place K → Gal(Ω/K))

theorem twist_eq (hχ : χ.comp ((places u l).proj S) = cyclotomic K Ω p) (v : S) :
    χ.comp (place (places u l) S f v) = twist u l p v := by
  apply DFunLike.ext
  intro x
  change χ ((places u l).localMap S v.val (f v.val) x) =
    (cyclotomic K Ω p) ((places u l).loc v.val x)
  rw [Places.local_apply,map_mul,map_mul,map_inv,mul_comm _ (χ ((places u l).proj S _)),
    mul_inv_cancel_right,← MonoidHom.comp_apply,hχ]

theorem unram_pair (req : ContainsRequired p S₀)
    (T D : Action R ((places u l).group S)) {j : ℕ}
    (e : FiniteDual T D χ j) (hχ : χ.comp ((places u l).proj S) = cyclotomic K Ω p)
    (v : S) (out : v.val ∉ S₀)
    {inv : (GroupAt v.val → GroupAt v.val → RationalCircle) → RationalCircle}
    (law : LocalTate (GroupAt v.val) R (twist u l p v.val) inv)
    (P : Pairing R (atLocal (place (places u l) S f) (Standard.continuous (places u l) S f) T v).H1
      (atLocal (place (places u l) S f) (Standard.continuous (places u l) S f) D v).H1 RationalCircle)
    (formula : CupFormula
      (T := atLocal (place (places u l) S f) (Standard.continuous (places u l) S f) T v)
      (D := atLocal (place (places u l) S f) (Standard.continuous (places u l) S f) D v)
      (fun a b => e.e.pair a b) inv P) :
    UnramifiedCup
      (T := atLocal (place (places u l) S f) (Standard.continuous (places u l) S f) T v)
      (D := atLocal (place (places u l) S f) (Standard.continuous (places u l) S f) D v)
      ((places u l).inertia v) P := by
  rcases v with ⟨v,hv⟩
  cases v with
  | inr w => exact (out (req.2 w)).elim
  | inl v =>
    let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
    have h : ¬ Above p v := fun a => out (req.1 v a)
    obtain ⟨φ,hφ⟩ := fin_unramified v
    let b : S := ⟨.inl v,hv⟩
    let el := localDual e (place (places u l) S f b) (Standard.continuous (places u l) S f b)
      _ (twist_eq u l f hχ b)
    have lc : IsLocallyConstant (digits j (twist u l p b.val)) :=
      (cyclo_lc j).comp_continuous ((places u l).continuous b.val)
    have ker : (places u l).inertia b.val ≤ (twist u l p b.val).ker :=
      fun g hg => cyclotomic_inertia v h (u v) g hg
    exact @vanish_cup R (GroupAt b.val) _ _ _ _ _ p j _ _ ((places u l).inertia b.val)
      (inferInstanceAs (finDegree v).ker.Normal)
      (inferInstanceAs (IsTopologicalGroup (FinGroup v)))
      (inferInstanceAs (CompactSpace (FinGroup v))) φ hφ el lc ker inv law.boundaries P formula

#print axioms twist_eq
#print axioms unram_pair
end NewProof.Selmer.Number
