module

public import NewProof.SelmerPrecision
public import NewProof.Cyclotomic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Precision choices on the absolute Galois group of a number field

The openness calculation is applied to the actual joint kernel of
the residual representation and determinant label. This supplies the
required norm without assuming any cyclotomic image condition.
-/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix IsLocalRing IsDiscreteValuationRing
set_option maxRecDepth 8500

variable {K R E D n : Type} [Field K] [NumberField K] [CommRing R]
  [IsDomain R] [IsDiscreteValuationRing R] [Group D] [TopologicalSpace D] [DiscreteTopology D]
  {p : ℕ} [Fact p.Prime] {π : R}

local notation "Γ" => Gal(AlgebraicClosure K/K)

lemma eventual_norm [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (P : Γ →* GL n (ResidueField R)) (d : Γ →* D)
    (hP : IsLocallyConstant (P : Γ → GL n (ResidueField R))) (hd : Continuous d) :
    EventualNorm (P.prod (d.prod (Cyclotomic.epsilon p K))).range := by
  let H := (P.prod d).ker
  have he : (H : Set (Γ)) = {g | P g = 1} ∩ {g | d g = 1} := by
    ext g
    change (P g,d g) = (1,1) ↔ P g = 1 ∧ d g = 1
    simp only [Prod.mk.injEq]
  have h : IsOpen (H : Set (Γ)) := by
    rw [he]
    exact (hP.isOpen_fiber 1).inter (((IsLocallyConstant.of_discrete (id : D → D)).comp_continuous hd).isOpen_fiber 1)
  obtain ⟨m,hm⟩ := (Cyclotomic.lemma_2_1 p K H h).2
  refine ⟨m,fun a ha => ?_⟩
  obtain ⟨g,hg,hu⟩ := hm a ha
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show (P g,d g) = (1,1) from hg)
  refine ⟨Cyclotomic.epsilon p K g,⟨g,?_⟩,hu⟩
  change (P g,d g,Cyclotomic.epsilon p K g) = _
  rw [h₁,h₂]

variable [CharZero R] [CharP (ResidueField R) p]

theorem ramification_index (hπ : Irreducible π) : ∃ e : ℕ, 0 < e ∧ addVal R (p : R) = e := by
  have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have top : addVal R (p : R) ≠ ⊤ := mt addVal_eq_top_iff.mp hp
  have mem : (p : R) ∈ IsLocalRing.maximalIdeal R :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast,CharP.cast_eq_zero])
  have le : (1 : ℕ∞) ≤ addVal R (p : R) := by
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton,← addVal_le_iff_dvd] at mem
    have hx := hπ.addVal_pow 1
    rw [pow_one,Nat.cast_one] at hx
    exact hx ▸ mem
  let e := (addVal R (p : R)).toNat
  have eq : addVal R (p : R) = e := (ENat.natCast_toNat top).symm
  rw [eq] at le
  exact ⟨e,by exact_mod_cast le,eq⟩

variable [Algebra ℤ_[p] R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] [CompactSpace R] [Finite D] [Fintype (ResidueField R)] [Algebra.IsAlgebraic ℤ_[p] R]
  [Field E] [CharZero E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

theorem number_field_precision {m : ℕ} (δ : D →* Rˣ) (hm : 2 ≤ m)
    (card : m ^ 2 < Fintype.card (ResidueField R))
    (hπ : Irreducible π) (adic : IsAdic (Ideal.span {π} : Ideal R))
    (hinj : Function.Injective (algebraMap ℤ_[p] R))
    (hp : Continuous (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    (P : Γ →* GL (Fin m) (ResidueField R)) (d : Γ →* D)
    (hP : IsLocallyConstant (P : Γ → GL (Fin m) (ResidueField R))) (hd : Continuous d) :
    Nonempty (Precision δ (P.prod (d.prod (Cyclotomic.epsilon p K))).range π
      (⟨0,by omega⟩ : Fin m) ⟨1,by omega⟩) := by
  obtain ⟨e,pos,ram⟩ := ramification_index (p := p) hπ
  exact choose_precision δ hm card hπ adic hinj hp hE pos ram P d (Cyclotomic.epsilon p K) hP hd
    (cyclotomicCharacter.continuous p K (AlgebraicClosure K)) (eventual_norm p P d hP hd)

#print axioms number_field_precision
end NewProof.Selmer.Triples
