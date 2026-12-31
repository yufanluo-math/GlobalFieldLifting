module

public import GlobalProof.Normalize
public import NewProof.SelmerScalarTransport

@[expose] public section


/-!
# Local Tate duality in a single coordinate

A multiplicative coboundary maps to zero in the Brauer group. The
cyclotomic change of variables transports the one local cup-product
hypothesis to every conjugated embedding.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open ValuativeRel
set_option maxRecDepth 11000
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 120000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {a : Point K} {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
  (C : LocalComparison a F E) (c : Cross K p)
  (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
  (ν : BrauerAt F E →+ RationalCircle)
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "χ" => MonoidHom.comp ε (Subgroup.subtype (D a))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F E] in
lemma brauerRead_boundary (f : Gal(E/F) → Eˣ) (hf : IsLocallyConstant f) :
    brauerRead F E (fun g h => action F E g (f h) / f (g*h) * f g) = 0 := by
  rw [brauerRead]
  split
  · apply Additive.toMul.injective
    exact (QuotientGroup.eq_one_iff _).mpr ⟨f,hf,fun _ _ => rfl⟩
  · rfl

include c in
theorem kills : KillsBoundaries (χ) (traceAt C r ν 1) := by
  intro j f lc killed
  obtain ⟨ζ,hζ,_⟩ := C.local_root (residue_ne C c j) (r.primitive j).pow_eq_one
  let q := localRoot C r c hζ.symm
  let d := Unified.digit (p^j) ∘ f
  let u (g : Gal(E/F)) := (roots q.primitive (d (C.e g))).toMul
  have hl : IsLocallyConstant u :=
    (lc.comp_continuous C.he).comp
      (fun x => (roots q.primitive (Unified.digit (p^j) x)).toMul)
  have hd (g : D a) : embed (p^j) (d g) = f g := Unified.embed_digit (killed g)
  have he (g h : Gal(E/F)) :
      read C r 1 (cycloRep j ((χ) (C.e g)) • f (C.e h) - f (C.e g * C.e h) + f (C.e g)) =
      action F E g (u h) / u (g*h) * u g := by
    rw [← hd,← hd,← hd,← Unified.embed_twist,← map_sub,← map_add,
      read_embed C c r hζ.symm,inv_one,map_one,Units.val_one,one_mul,← map_mul C.e]
    change (roots q.primitive ((NewProof.Local.cycloDigits K (AlgebraicClosure K) p j
        (C.e g).val).val * d (C.e h) - d (C.e (g*h)) + d (C.e g))).toMul =
      (g • (roots q.primitive (d (C.e h))).toMul) / _ * _
    rw [map_add,map_sub,act_roots q.primitive g _ (q.action g)]
    rfl
  unfold traceAt
  simp only [he]
  rw [brauerRead_boundary u hl,map_zero]

include c in
theorem trace_scale (t : Γ) (j : ℕ) (z : D a → D a → RationalCircle)
    (kill : ∀ g h, p^j • z g h = 0) :
    traceAt C r ν t z = traceAt C r ν 1 (fun g h => cycloRep j (ε t⁻¹) • z g h) := by
  obtain ⟨ζ,hζ,_⟩ := C.local_root (residue_ne C c j) (r.primitive j).pow_eq_one
  let f (g h : D a) := Unified.digit (p^j) (z g h)
  have he (g h : D a) : embed (p^j) (f g h) = z g h := Unified.embed_digit (kill g h)
  have t' := conjugated C c r ν t f hζ.symm
  simp only [he,embed_mul] at t'
  exact t'

def TateCup (G : Type) [Group G] [TopologicalSpace G] (R : Type) [CommRing R]
    (ω : G →* ℤ_[p]ˣ) (inv : (G → G → RationalCircle) → RationalCircle) : Prop :=
  ∀ (T B : Action R G) (j : ℕ) (e : FiniteDual T B ω j),
    ∃ t : T.H1 →+ B.H1 →+ RationalCircle, Function.Injective t.flip ∧
      ∀ (x : T.cycles) (y : B.cycles), t (T.cl x) (B.cl y) = inv (cup e x y)

include c in
theorem tate {R : Type} [CommRing R] (h : TateCup (D a) R (χ) (traceAt C r ν 1))
    (t : Γ) : LocalTate (D a) R (χ) (traceAt C r ν t) := by
  have law : LocalTate (D a) R (χ) (traceAt C r ν 1) := ⟨kills C c r ν,h⟩
  exact law.transport (ε t⁻¹) (trace_scale C c r ν t)

#print axioms kills
#print axioms trace_scale
#print axioms tate
end GlobalProof.FF.Normalize
end
