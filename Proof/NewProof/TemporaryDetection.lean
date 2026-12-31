module

public import NewProof.TemporaryPrime
public import NewProof.TemporaryLevel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Applying the finite diagonal detection theorem to the old tests

The cyclotomic character is defined on the joint image itself. In
particular it need not extend to the entire group of coefficient units.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia Diagonal PowerSeries IsLocalRing
open scoped PowerSeries.WithPiTopology
variable {R ι G P B Γ J L k E : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Field k] [CommGroup E]
    {X : Sites G P B} {I : Ideal R} {p w m : ℕ} {z : Rˣ} {mark : ι → B}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p} {D : G →* J}
    {Q : Γ →* GL ι (trunc I w)} [Module (ZMod p) (T ι I w)]
    {t : L → B} {U : ∀ i, X.decomp (t i) →* GL ι R}
    [Fintype L] [DecidableEq P] [Fact p.Prime]
    {A : J →* GL ι (trunc I m)} {δ : G →* Rˣ} {ε : G →* E}
    {EJ : J →* (Rˣ × E)} {ν : J →* (ZMod p)ˣ}
    [Finite k] [TopologicalSpace k] [DiscreteTopology k] [CharP k p] [Algebra (ZMod p) k]
    [IsLocalRing R]

/-- A simultaneous local orthogonality condition forces the scaled test
to be an actual twisted coboundary. -/
theorem detect {π : R} {b c r : ℕ} (i₀ : ι) (hb : LevelBounds k i₀ b c w)
    (hw : 2 ≤ w) (hbc : b+c ≤ w-1) (hm : w+1 ≤ m)
    (hi : I = Ideal.span {π}) (hp : π ∈ maximalIdeal R)
    (s : trunc I (w+1) ≃+* Level k (w+1)) (hs : level k (w+1) PowerSeries.X = s (proj I (w+1) π))
    (hu : z.val = 1+π) (hz : z^(p^r) = 1)
    (W : ∀ i, Choice X (t i) (U i) I mark z (χ.comp σ) inv)
    (hU : ∀ i, Mixed.LocalLift (X.decomp (t i)) (A.comp D) δ (U i))
    (hmk : ∀ j, ∃ i, t i = mark j)
    (hJ : JointImage A EJ (proj I m π))
    (hD : Function.Surjective D) (hE : ∀ g, EJ (D g) = (δ g,ε g))
    (hε : ∀ j, ε (X.τ (mark j)) = 1) (hχ : ∀ x, ν (D x) = χ (σ x))
    (hν : ∀ x, ε x = 1 → χ (σ x) = 1)
    (hQ : ∀ g, Q (σ g) = GeneralLinearGroup.map (red I ((Nat.le_succ w).trans hm)) (A (D g)))
    (ψ : subtests D X σ (action p Q) χ (places X t))
    (hψ : ∀ u, variation D σ (action p Q) χ inv t (spaceChange W w) u ψ = 0) :
    Killed σ (action p Q) χ (fun v => proj I w (π^(w-1)) • v) ψ.val.val := by
  have hI : I ≤ maximalIdeal R := by rw [hi]; exact (Ideal.span_singleton_le_iff_mem _).mpr hp
  let : IsLocalRing (trunc I m) := quotient_local hI (by omega)
  let q := (lower k w).comp (reduction hm s)
  obtain ⟨e,heπ,he⟩ := level_equiv hi s hs hm
  let P' := (GeneralLinearGroup.map q).comp A
  have hP (x) : P' (D x) = GeneralLinearGroup.map e.toRingHom (Q (σ x)) := by
    rw [hQ]
    change GeneralLinearGroup.map ((lower k w).comp (reduction hm s)) (A (D x)) = _
    rw [← he]; rfl
  obtain ⟨η,hη,hψ'⟩ := dual_descend e hD hP hχ ψ.val.val ψ.val.property.2.1 ψ.property
  apply dual_killed e hP hχ ψ.val.val hψ'
  rw [map_pow,map_pow,heπ]
  have hu' : (Units.map (proj I m).toMonoidHom z).val = 1 + proj I m π := by
    change proj I m z.val = _
    rw [hu,map_add,map_one]
  have hn : IsNilpotent (Ideal.span {proj I m π}) := by
    rw [← layer_uniformizer hi]
    exact layer_nilpotent I m
  have hz' : (z,(1:E))^(p^r) = 1 := by simp [hz]
  have hχ' (g : J) (hg : EJ g ∈ Subgroup.zpowers (z,(1:E))) : ν g = 1 := by
    obtain ⟨x,rfl⟩ := hD g
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [hχ]
    apply hν
    rw [hE] at hj
    simpa using congrArg Prod.snd hj.symm
  apply diagonal_finite i₀ hb (by omega) hbc hJ hu' (quotient_mem hi) hn hz'
    hχ' (reduction hm s) (reduction_surjective hm s) (reduction_kernel hi hm s) hs hη
  intro j
  obtain ⟨i,hij⟩ := hmk j
  exact prime_test hi _ e q he W hU hE hε hQ ψ hψ hψ' i j hij

#print axioms detect
end NewProof.Temporary
end
