module

public import NewProof.MixedTargets

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Assembly of the mixed-height step from the two prime-introduction
outputs. The targets at old sites may already include the permitted diagonal
changes. Neither the full congruence image nor the Frobenius correction is
an input. The current and output representations have different heights. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix IsDiscreteValuationRing
variable {G P B D R ι U Λ : Type} [Group G] [TopologicalSpace G] [DecidableEq P]
  [CommGroup D] [Finite D] [Group U] [Fintype ι] [DecidableEq ι] [Fintype Λ]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Sites G P B} {S : Finset P} {I : Ideal R} {π : R} {i j : ι}
  {p r w m a h L s e : ℕ} [Fact p.Prime] [Module (ZMod p) (R ⧸ I)]
  [IsAdicComplete I R] [∀ k, Finite (trunc I k)]
  {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup ι R}
  {ρ : G →* GL ι (R ⧸ I)} {δ : G →* D} {d : D →* Rˣ}
  {ε : G →* (trunc I L)ˣ} {η : G →* U}
  {P₀ : G →* GL ι (trunc I h)} {Pm : G →* GL ι (trunc I m)}
  {A₀ : G →* GL ι (trunc I (m+1))}

theorem mixed_step (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hm : 3*w ≤ m) (ha : a+w = m+1) (hh : 2 ≤ h) (ham : a ≤ m) (hm' : 2 ≤ m)
    (hL : s < L) (hLm : m+1+e ≤ L) (hij : i ≠ j)
    (ht : RegularMatrices f π s e i j Q₀ t)
    (marks : Marks p π hh P₀ (d.comp δ) ε)
    (hinit : Agree hh hm' P₀ Pm)
    (hρ : ∀ g, GeneralLinearGroup.map (res I (by omega)) (Pm g) = ρ g)
    (hδ : IsLocallyConstant δ) (hδS : X.Supported S δ)
    (hη : ε.ker ≤ η.ker) (norm : P → ℕ)
    (places : ∀ b : B, X.prime b ∉ S → PrimeData X b p (norm (X.prime b)))
    (cyclo : ∀ b : B, X.prime b ∉ S → (ε (X.φ b)).val = proj I L (norm (X.prime b):R))
    (agree : Agree ham (Nat.le.step ham) Pm A₀)
    (det : ∀ g, GeneralLinearGroup.det (A₀ g) =
      Units.map (proj I (m+1)).toMonoidHom (d (δ g)))
    (sel : Λ → B) (hinj : X.Distinct sel) (havoid : X.Avoids sel S)
    (hsupp : X.Supported (S ∪ Finset.univ.image (X.prime ∘ sel)) A₀)
    (hlc : IsLocallyConstant A₀)
    (htemp : ∀ l, X.Split (WidthKernel (layerIdeal I m) w Pm η) (sel l) ∧
      TemporaryAt X (sel l) (Nat.le.step ham) A₀ δ ε hij π (f Q₀) w (t Q₀))
    (move : Moving p X (WidthKernel (layerIdeal I m) w Pm η)
      (gamma (layerIdeal I (m+1)) a) S A₀ (δ.prod ε))
    (avoid : Finset P) :
    ∃ (S' : Finset P) (A : G →* GL ι (trunc I (m+1))),
      S ⊆ S' ∧ X.Supported S' A ∧ IsLocallyConstant A ∧ Agree ham (Nat.le.step ham) Pm A ∧
      (∀ g, GeneralLinearGroup.map (res I (Nat.le_add_left 1 m)) (A g) = ρ g) ∧
      (∀ g, GeneralLinearGroup.det (A g) = Units.map (proj I (m+1)).toMonoidHom (d (δ g))) ∧
      (joint ρ (d.comp δ) ε).map A = gamma (layerIdeal I (m+1)) 1 ∧
      (∀ b, X.prime b ∈ S → ∀ σ : X.decomp b →* GL ι R, OldTarget X b A₀ (d.comp δ) a σ →
        ∃ U ∈ gamma (ι:=ι) I a, ∃ σ' : X.decomp b →* GL ι R,
          LocalLift (X.decomp b) A (d.comp δ) σ' ∧ ∀ g, σ' g = U * σ g * U⁻¹) ∧
      ∀ q ∈ S', q ∉ S → q ∉ avoid ∪ Finset.univ.image (X.prime ∘ sel) ∧
        ∃ (b : B) (hb : X.prime b ∉ S), X.prime b = q ∧ X.Split (ρ.ker ⊓ δ.ker) b ∧
          NewAt X b (places b hb) A (d.comp δ) a m s hij (f Q₀) t := by
  have hp' : p.Prime := Fact.out
  have hw' : 1 ≤ w := hw.symm ▸ pow_pos hp'.pos r
  have ha' : 2 ≤ a := by omega
  have hne : I ≠ ⊤ := by rw [hI]; exact fun h => hπ.not_isUnit (Ideal.span_singleton_eq_top.mp h)
  have hz : (p:R) ∈ I^(w+1) := by
    rw [hI,valuation_mem hπ,hp]; exact_mod_cast he
  have hpI : (p:R) ∈ I := Ideal.pow_le_self (by omega) hz
  have hzn : (p:trunc I (m+1)) ∈ (layerIdeal I (m+1))^(w+1) := by
    rw [layerIdeal,← Ideal.map_pow,← map_natCast (proj I (m+1))]
    exact Ideal.mem_map_of_mem _ hz
  have hρ₀ := agree.residual (by omega) hρ
  obtain ⟨hD,hd⟩ := marks.full i hI (hinit.trans (agree.weaken ha')) hρ₀ det
  let : IsLocalRing (trunc I (m+1)) := local_trunc hne (by omega)
  have ht' (l) := And.intro (htemp l).1 ((htemp l).2.input hI hπ ha d det)
  obtain ⟨S',A,hS,hA,hc,hcl,hD',hold,hnew⟩ :=
    mixed_after_temporary i (layer_span_one hI _) hp' hw hzn (layer_nilpotent I _)
      hD (show joint ρ (d.comp δ) ε ≤ ε.ker from inf_le_right) hd
      (agree.width (by omega) hη) (by omega) move avoid sel hinj havoid hsupp hlc ht'
  have he' := agree.close hcl
  have hr := he'.residual (by omega) hρ
  refine ⟨S',A,hS,hA,hc,he',hr,fun g => (hcl.determinant g).trans (det g),hD',?_,?_⟩
  · intro b hb σ hσ
    exact (hσ.update (hold b hb).1).lift i hne (by omega) (by omega)
  · intro q hq hq'
    obtain ⟨havoid',b,hb,hK,hg⟩ := hnew q hq hq'
    have hb' : X.prime b ∉ S := hb.symm ▸ hq'
    have hspl : X.Split ρ.ker b :=
      (show X.decomp b ≤ _ from hK).trans (width_residual hw' (by omega) hρ)
    exact ⟨havoid',b,hb',hb,hg.localLift (places b hb') hI hπ hpI (by omega) hL hLm ht hc
      hr hspl hδ (hδS b hb') (cyclo b hb') d⟩

end NewProof.Mixed
