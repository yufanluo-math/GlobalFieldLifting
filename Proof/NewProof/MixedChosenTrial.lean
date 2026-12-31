module

public import NewProof.MixedChosenOld
public import NewProof.TemporaryTrial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Construct the temporary extension with the basis separately
prescribed at every diagonal mark. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

open IsDiscreteValuationRing
variable [IsDomain R] [IsDiscreteValuationRing R] [Fact p.Prime]
    {norm : P → ℕ} {q : ℕ} {i j : ι} {hij : i ≠ j} {Q : R}
    {t : ℤ_[p] → SpecialLinearGroup ι R} {F : Criterion X ι R}
    {T : PrimeData X b p q} {σ : X.decomp b →* GL ι R}

variable {D U : Type} [CommGroup D] [Group U]
    {w L e r : ℕ} {ε : G →* (trunc I L)ˣ} {η : G →* U} {d : D →* Rˣ} {δ₀ : G →* D}
    {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]} {π : R}
    {ρ : G →* GL ι (R ⧸ I)} {P₀ : G →* GL ι (trunc I h)}
    {S₀ : Finset P}


structure TrialIn (basis : ι → GL ι R) (W : Selection X S A (d.comp δ₀) mark z F)
    (η : G →* U) (ε : G →* (trunc I L)ˣ) (ham : a ≤ m) (w : ℕ) (hij : i ≠ j)
    (π Q : R) (T₀ : SpecialLinearGroup ι R) where
  rep : G →* GL ι (trunc I (m+1))
  agree : Agree ham (Nat.le.step ham) A rep
  det : ∀ g, GeneralLinearGroup.det (rep g) =
      Units.map (proj I (m+1)).toMonoidHom (d (δ₀ g))
  Λ : Type
  fin : Fintype Λ
  sel : Λ → B
  dist : X.Distinct sel
  out : X.Avoids sel S
  supp : let _ := fin
         X.Supported (S ∪ univ.image (X.prime ∘ sel)) rep
  lc : IsLocallyConstant rep
  temp : ∀ l, X.Split (WidthKernel (layerIdeal I m) w A η) (sel l) ∧
      TemporaryAt X (sel l) (Nat.le.step ham) rep δ₀ ε hij π Q w T₀
  keep : ∀ v : S, RetainsIn basis X (W.atPrime v) (W.rep v) rep (d.comp δ₀) a mark z

end NewProof.Mixed
end

noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Inertia Diagonal IsLocalRing
open scoped PowerSeries.WithPiTopology
variable {R ι G P B Γ J D U k : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [Group J] [CommGroup D] [Group U] [Field k]
    {X : Sites G P B} {I : Ideal R} {p w m a ℓ : ℕ} {z : Rˣ} {mark : ι → B}
    {σ : G →* Γ} {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p} {β : G →* J}
    {Q : Γ →* GL ι (trunc I w)} [Module (ZMod p) (T ι I w)]
    [DecidableEq P] [Fact p.Prime]
    {A : J →* GL ι (trunc I m)} {δ : J →* Rˣ} {π : R}
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete I R]
    [∀ n, Finite (trunc I n)] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Finite J]
    {δ₀ : G →* D} {d : D →* Rˣ} {ε : G →* (trunc I ℓ)ˣ}
    {i j : ι} {q : R} {Y₀ : SpecialLinearGroup ι R}
    {Pm : G →* GL ι (trunc I m)} {F : Mixed.Criterion X ι R} {S : Finset P}
    {η : G →* U} {ν : J →* (ZMod p)ˣ} {EJ : J →* (Rˣ × (trunc I ℓ)ˣ)}
    [Finite k] [TopologicalSpace k] [DiscreteTopology k] [CharP k p] [Algebra (ZMod p) k]

theorem trial_in {b c r : ℕ} (W : Mixed.Selection X S Pm (d.comp δ₀) mark z F)
    (basis : ι → GL ι R) (given : ∀ v i, W.atPrime v = mark i →
      Mixed.ImageIn (basis i) X (W.atPrime v) I i z (W.rep v))
    (ha : a ≤ m) (len : a+w = m+1) (hij : i ≠ j)
    (hb : LevelBounds k i b c w) (hw : 2 ≤ w) (hbc : b+c ≤ w-1) (hm : 3*w ≤ m)
    (hi : I = Ideal.span {π}) (hp : Irreducible π)
    (s : trunc I (w+1) ≃+* Level k (w+1)) (hs : level k (w+1) PowerSeries.X = s (proj I (w+1) π))
    (hu : z.val = 1+π) (hz : z^(p^r) = 1)
    (eA : A.comp β = Pm) (ed : δ.comp β = d.comp δ₀)
    (hdet : ∀ x, GeneralLinearGroup.det (A x) = Units.map (proj I m).toMonoidHom (δ x))
    (hd : Function.Injective d)
    (hJ : JointImage A EJ (proj I m π)) (onto : Function.Surjective β)
    (hE : ∀ g, EJ (β g) = (δ (β g),ε g)) (hε : ∀ j, ε (X.τ (mark j)) = 1)
    (hχ : ∀ x, ν (β x) = χ (σ x)) (hν : ∀ x, ε x = 1 → χ (σ x) = 1)
    (hQ : ∀ g, Q (σ g) = GeneralLinearGroup.map (red I (by omega : w ≤ m)) (A (β g)))
    (hβ : IsLocallyConstant β) (sup : X.Supported S β)
    (le : β.ker ≤ σ.ker) (su : X.Supported S σ)
    (hσ : σ.ker = Mixed.WidthKernel (layerIdeal I m) w Pm η)
    (ar : Inputs X σ (action p Q) χ inv S) (hinv : ∀ r, KillsBoundaries X σ χ inv r)
    (dist : X.Distinct mark) (hmark : ∀ i, X.prime (mark i) ∈ S)
    (fr : ∀ i, ∃ u, ScalarFacts X (mark i) (χ.comp σ) inv u)
    (presc : ∀ V : GL ι R, ∃ x, σ x = 1 ∧ δ (β x) = 1 ∧ (ε x).val = proj I ℓ q ∧
      A (β x) = GeneralLinearGroup.map (proj I m) (Mixed.frame V Y₀)) :
    Nonempty (Mixed.TrialIn basis W η ε ha w hij π q Y₀) := by
  have hπ : π ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hp.not_isUnit
  have hI' : I ≠ ⊤ := ne_top_of_le_ne_top
    (Ideal.IsMaximal.ne_top (inferInstance : (maximalIdeal R).IsMaximal))
    (by rw [hi]; exact (Ideal.span_singleton_le_iff_mem _).mpr hπ)
  have hU : ∀ v, Mixed.LocalLift (X.decomp (W.atPrime v)) (A.comp β) (δ.comp β) (W.rep v) := by
    rw [eA,ed]
    exact W.lifts
  have mk : ∀ j, ∃ v, W.atPrime v = mark j := fun j => ⟨_,W.at_mark j (hmark j)⟩
  choose H hH using fun v => choose_in basis dist (given v) fr
  have orth := detect i hb hw hbc (by omega : w+1 ≤ m) hi hπ s hs hu hz H hU mk
    hJ onto hE hε hχ hν hQ
  rw [← show m-a = w-1 by omega] at orth
  have eqS : places X W.atPrime = S := W.support
  rw [← eqS] at ar su sup
  let tr := ar.compact _ W.atPrime W.distinct (Finset.Subset.refl _)
  obtain ⟨f,hf⟩ := section_exists (fiber.onto i (by omega : w ≤ m) le_rfl hdet) hβ sup
  obtain ⟨d',ann,ret⟩ := fiber.old_in ha hi hp.ne_zero (by omega : w ≤ a) hI' (by omega)
    hf hβ (fun g => (hQ g).symm) ar.cont su (fun _ => hinv _) tr hU H basis hH orth
  have hδ (x) (h : δ (β x) = 1) : δ₀ x = 1 :=
    hd (((DFunLike.congr_fun ed x).symm.trans h).trans (map_one d).symm)
  have ee (x y) (h : β x = β y) : ε x = ε y :=
    congrArg Prod.snd ((hE x).symm.trans ((congrArg EJ h).trans (hE y)))
  obtain ⟨Λ,fin,t,C,dt,out,lc,supp,agree,det,temp,keep⟩ :=
    fiber.lift_in basis ha (Nat.le.step ha) len hi hp.ne_zero (by omega) (by omega)
      hij ar W.distinct hβ sup le hδ ee (fun g => (hQ g).symm) hf tr d' ann ret presc
  rw [eA] at agree
  rw [ed] at keep
  rw [eqS] at out supp
  rw [hσ] at temp
  refine ⟨C,agree,?_,Λ,fin,t,dt,out,supp,lc,temp,keep⟩
  intro x
  rw [det,show δ (β x) = d (δ₀ x) from DFunLike.congr_fun ed x]

#print axioms trial_in
end NewProof.Temporary
end
