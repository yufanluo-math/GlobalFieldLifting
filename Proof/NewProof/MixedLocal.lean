module

public import NewProof.MixedNorm

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integral local output at a replacement prime. The arithmetic inputs are
the tame presentation, the prime-to-p residue cardinality and the value of
the cyclotomic character on the given arithmetic Frobenius. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix IsDiscreteValuationRing
variable {G P B D R ι : Type} [Group G] [TopologicalSpace G] [CommGroup D]
variable [CommRing R] [Fintype ι] [DecidableEq ι]
variable {X : Sites G P B} {b : B} {I : Ideal R} {i j : ι}
variable {n a m w L q p : ℕ}

abbrev localFrob (X : Sites G P B) (b : B) : X.decomp b := ⟨X.φ b,X.φmem b⟩
abbrev localTame (X : Sites G P B) (b : B) : X.decomp b :=
  ⟨X.τ b,X.ile b (X.τmem b)⟩

structure PrimeData (X : Sites G P B) (b : B) (p q : ℕ) where
  coprime : p.Coprime q
  tame : Tame (X.decomp b) (localFrob X b) (localTame X b) q
  wild : ∀ g ∈ tame.W, (g:G) ∈ X.inertia b

theorem PrimeData.unramified (T : PrimeData X b p q) [Finite D]
    {δ : G →* D} (hl : IsLocallyConstant δ) (hu : ∀ g ∈ X.inertia b, δ g = 1)
    (he : δ (X.φ b) = 1) : X.Split δ.ker b := by
  let d := δ.comp (X.decomp b).subtype
  have hd : d = 1 := T.tame.unique d 1 (hl.comp_continuous continuous_subtype_val)
    (IsLocallyConstant.const 1) (fun g hg => hu g (T.wild g hg)) (fun _ _ => rfl)
      he (hu _ (X.τmem b))
  intro g hg
  change d ⟨g,hg⟩ = 1
  rw [hd]; rfl

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R} {s e : ℕ}

/-- The finite data after a move. The external coordinate records the full
finite determinant and the cyclotomic character at precision L. -/
def NormGoal (I : Ideal R) (a m n L : ℕ) (hij : i ≠ j)
    (Q : R) (F : SpecialLinearGroup ι R) (c : D × (trunc I L)ˣ)
    (τ φ : GL ι (trunc I n)) : Prop :=
  c.1 = 1 ∧ c.2.val = proj I L Q ∧
    ∃ (U : GL ι R) (y : R), (a : ℕ∞) ≤ addVal R y ∧ addVal R y ≤ m ∧
      τ = GeneralLinearGroup.map (proj I n) (frame U (SpecialLinearGroup.transvection hij y)) ∧
      φ = GeneralLinearGroup.map (proj I n) (frame U F)

variable [Fact p.Prime] {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]}
variable {t : ℤ_[p] → SpecialLinearGroup ι R} {δ : G →* D} {d : D →* Rˣ}
variable {ε : G →* (trunc I L)ˣ} {ρ : G →* GL ι (R ⧸ I)}
variable {A : G →* GL ι (trunc I n)} {hij : i ≠ j}

/-- Integral lifted local data, in an integral basis U. -/
def NewAt (X : Sites G P B) (b : B) (T : PrimeData X b p q)
    (A : G →* GL ι (trunc I n)) (δ : G →* Rˣ) (a m s : ℕ)
    (hij : i ≠ j) (Q : R) (t : ℤ_[p] → SpecialLinearGroup ι R) : Prop :=
  (s : ℕ∞) < addVal R ((q:R)-Q) ∧
    ∃ (σ : X.decomp b →* GL ι R) (U : GL ι R) (y : R),
      LocalLift (X.decomp b) A δ σ ∧ T.tame.W ≤ σ.ker ∧
      (a : ℕ∞) ≤ addVal R y ∧ addVal R y ≤ m ∧
      σ (localFrob X b) = frame U (t (q:ℤ_[p])) ∧
      σ (localTame X b) = frame U (SpecialLinearGroup.transvection hij y)

variable [Finite D] [IsAdicComplete I R] [∀ h, Finite (trunc I h)]

theorem NormGoal.localLift (T : PrimeData X b p q) (hI : I = Ideal.span {π})
    (hπ : Irreducible π) (hp : (p:R) ∈ I) (hn : 1 ≤ n) (hL : s < L) (hLn : n+e ≤ L)
    (ht : RegularMatrices f π s e i j Q₀ t) (hc : IsLocallyConstant A)
    (hρ : ∀ g, GeneralLinearGroup.map (res I hn) (A g) = ρ g) (hspl : X.Split ρ.ker b)
    (hd : IsLocallyConstant δ) (hu : ∀ g ∈ X.inertia b, δ g = 1)
    (hε : (ε (X.φ b)).val = proj I L (q:R))
    (hg : NormGoal I a m n L hij (f Q₀) (t Q₀) ((δ.prod ε) (X.φ b))
      (A (X.τ b)) (A (X.φ b))) (d : D →* Rˣ) :
    X.Split (ρ.ker ⊓ δ.ker) b ∧ NewAt X b T A (d.comp δ) a m s hij (f Q₀) t := by
  subst I
  let J := Ideal.span {π}
  obtain ⟨hδ,he,U,y,hya,hym,hτ,hφ⟩ := hg
  have hsδ := T.unramified hd hu hδ
  have hq : π^L ∣ (q:R) - f Q₀ := by
    have h' := Ideal.Quotient.eq.mp (hε.symm.trans he)
    rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h'
  obtain ⟨hs,hf,hr⟩ := ht.replacement hπ hij U y hL hLn hq
  have hA (g : X.decomp b) : A g ∈ principal (layerIdeal J n) 1 := by
    rw [principal_eq_ker (layer_kernel J hn),MonoidHom.mem_ker,hρ]
    exact hspl g.property
  let M := A.comp (X.decomp b).subtype
  have hM : IsLocallyConstant M := hc.comp_continuous continuous_subtype_val
  obtain ⟨σ,hw,hF,hT,hg,hl⟩ := T.tame.integral T.coprime hp hM hA
    (frame_det U _) (frame_det U _) hr (hφ.trans hf.symm) hτ
  refine ⟨le_inf hspl hsδ,hs,σ,U,y,⟨?_,hl⟩,hw,hya,hym,hF,hT⟩
  intro g
  refine ⟨(hg g).1,?_⟩
  rw [(hg g).2,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hsδ g.property),map_one]

end NewProof.Mixed
