module

public import GlobalProof.NormalizeBrauer
public import GlobalProof.NormalizeUnits
public import NewProof.SelmerRootSequence

@[expose] public section


/-!
# A single choice of coordinates for all levels and conjugate local maps

The map x ↦ t x t⁻¹ uses the embedding B ∘ t⁻¹. This inverse is important
for the comparison with the compact-support trace.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [Algebra F E] [IsSepClosure F E]
  {m : ℕ} [NeZero m]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {a : Point K}
  (C : LocalComparison a F E) (c : Cross K p)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε[" j "]" => NewProof.Local.cycloDigits K (AlgebraicClosure K) p j
variable (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)

include c in
lemma action_root (g : Γ) (j : ℕ) :
    g (r.val j) = r.val j ^ (ε[j] g).val.val := by
  let : NeZero (p : K) := ⟨fun h => c.ne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)⟩
  let : NeZero (p : Ω) := ⟨by
    rw [← map_natCast (algebraMap K Ω)]
    exact (map_ne_zero (algebraMap K Ω)).mpr (NeZero.ne (p : K))⟩
  let : ∀ n, HasEnoughRootsOfUnity Ω (p^n) := fun _ => inferInstance
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut Γ Ω g)
    (r.val j) (r.primitive j).pow_eq_one

include c C in
lemma residue_ne (j : ℕ) : ((p^j : ℕ) : 𝓀[F]) ≠ 0 := by
  rw [Nat.cast_pow]
  refine pow_ne_zero _ ?_
  intro h
  have h' : (p : IsLocalRing.ResidueField a.v.val) = 0 := C.residue.injective
    (by rw [map_natCast,map_zero,h])
  exact away c a.v (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h')

include c C in
lemma sep_ne (j : ℕ) : ((p^j : ℕ) : E) ≠ 0 := by
  have h : (p : K) ≠ 0 := fun t => c.ne
    (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) t)
  intro e
  apply h
  apply (algebraMap K Ω).injective
  apply C.B.injective
  rw [map_natCast,map_zero,map_natCast,map_zero]
  apply (eq_zero_of_pow_eq_zero (n := j))
  rw [← Nat.cast_pow,← map_natCast C.j,e,map_zero]

def read (t : Γ) (x : RationalCircle) : Eˣ := by
  classical
  exact if h : ∃ y : Eˣ, C.j y.val = C.B (t⁻¹ (r.read x)) then h.choose else 1

lemma read_eq (t : Γ) (x : RationalCircle) (y : Eˣ)
    (h : C.j y.val = C.B (t⁻¹ (r.read x))) : read C r t x = y := by
  have hh : ∃ z : Eˣ, C.j z.val = C.B (t⁻¹ (r.read x)) := ⟨y,h⟩
  rw [read,dif_pos hh]
  exact Units.ext (C.j.injective (hh.choose_spec.trans h.symm))

variable {j : ℕ} {ζ : E} (hz : C.j ζ = C.B (r.val j))

omit [Fact p.Prime] in
lemma primitive (hz' : C.j ζ = C.B (r.val j)) : IsPrimitiveRoot ζ (p^j) := by
  apply IsPrimitiveRoot.of_map_of_injective (f := C.j) _ (show Function.Injective C.j from C.j.injective)
  rw [hz']
  exact (r.primitive j).map_of_injective C.B.injective

def localRoot (c : Cross K p) (hz' : C.j ζ = C.B (r.val j)) :
    LocalRoot F E ((ε[j]).comp (D a).subtype) where
  equiv := C.e
  continuous := C.he
  inverse := C.continuous_symm
  ξ := ζ
  primitive := primitive C r hz'
  action g := by
    apply C.j.injective
    change C.j (g ζ) = C.j (ζ ^ (ε[j] (C.e g).val).val.val)
    rw [← C.comm g _ _ hz'.symm,action_root c,map_pow,map_pow,hz']

include c in
lemma read_embed (t : Γ) (x : ZMod (p^j)) :
    read C r t (embed (p^j) x) =
      (roots (primitive C r hz) ((ε[j] t⁻¹).val * x)).toMul := by
  apply read_eq
  rw [NewProof.Selmer.Number.RootSequence.read,
    Standard.rootCoordinate_embed r.val r.primitive r.step,map_pow,action_root c,
    ← pow_mul, map_pow,← hz,← map_pow,← roots_cast (primitive C r hz),
    Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

def traceAt (ν : BrauerAt F E →+ RationalCircle) (t : Γ)
    (z : D a → D a → RationalCircle) : RationalCircle :=
  ν (brauerRead F E (fun g h => read C r t (z (C.e g) (C.e h))))

include c in
theorem trace_embed (ν : BrauerAt F E →+ RationalCircle) (t : Γ) (z : D a → D a → ZMod (p^j)) :
    traceAt C r ν t (fun g h => embed (p^j) (z g h)) =
    ν (brauerRead F E (fun g h =>
      (roots (primitive C r hz) ((ε[j] t⁻¹).val * z (C.e g) (C.e h))).toMul)) := by
  unfold traceAt
  simp only [read_embed C c r hz]

include c in
theorem conjugated (ν : BrauerAt F E →+ RationalCircle) (t : Γ) (z : D a → D a → ZMod (p^j))
    (hz' : C.j ζ = C.B (r.val j)) :
    traceAt C r ν t (fun g h => embed (p^j) (z g h)) =
    traceAt C r ν 1 (fun g h => embed (p^j) ((ε[j] t⁻¹).val * z g h)) := by
  rw [trace_embed C c r hz' ν t z,trace_embed C c r hz' ν 1
    (fun g h => (ε[j] t⁻¹).val * z g h)]
  simp only [inv_one,map_one,Units.val_one,one_mul]

include c in
theorem conjugated_action (t : Γ) (g : D a) (x : ZMod (p^j)) (hz' : C.j ζ = C.B (r.val j)) :
    C.e.symm g • read C r t (embed (p^j) x) =
      read C r t (embed (p^j) ((ε[j] (t * g.val * t⁻¹)).val * x)) := by
  rw [read_embed C c r hz',read_embed C c r hz']
  have h : C.e.symm g ζ = ζ ^ (ε[j] g.val).val.val := by
    have e := (localRoot C r c hz').action (C.e.symm g)
    change C.e.symm g ζ = ζ ^ (ε[j] (C.e (C.e.symm g)).val).val.val at e
    rwa [C.e.apply_symm_apply] at e
  have he : ε[j] (t * g.val * t⁻¹) = ε[j] g.val := by
    rw [map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul]
  rw [act_roots _ _ _ h,he,mul_left_comm]

theorem coordinate (ν : BrauerAt F E →+ RationalCircle) [NeZero ((p^j : ℕ) : E)]
    (z : scalarCycles ((ε[j]).comp (D a).subtype)) :
    embed (p^j) ((localRoot C r c hz).invariant ν ((scalarBoundaries _).mkQ z)) =
    traceAt C r ν 1 (fun g h => embed (p^j) (z.val g h)) := by
  rw [trace_embed C c r hz ν 1 z.val,LocalRoot.invariant_apply]
  simp only [inv_one,map_one,Units.val_one,one_mul]
  rfl

#print axioms coordinate
#print axioms trace_embed
#print axioms conjugated
#print axioms conjugated_action
end GlobalProof.FF.Normalize
end
