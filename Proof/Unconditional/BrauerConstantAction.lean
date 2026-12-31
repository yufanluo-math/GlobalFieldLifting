module

public import GlobalProof.LocalFrameAction
public import GlobalProof.NormalizeUnits
public import GlobalProof.CGPlaces

@[expose] public section


/-! A constant of degree dividing m belongs, after comparison with a
completion, to the unramified local level m. Arithmetic Frobenius acts
by raising to the cardinality of the residue field. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open ValuativeRel GroundTheory.LocalField Normalize
set_option maxRecDepth 9500
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] {a : Point K}
    {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    (C : LocalComparison a F E) {q d m : ℕ} [NeZero m]

theorem constant_action (hcard : Nat.card 𝓀[F] = q^d)
    (g : Gal(E/F)) (x : AlgebraicClosure K) (hx : x^(q^m) = x) :
    (C.e g).val x = x^(q^(d*(deg F E m g).val)) := by
  rw [pow_mul q d,← hcard]
  let t := Nat.card 𝓀[F]
  have hp : 0 < t := Nat.card_pos
  by_cases hx0 : x = 0
  · rw [hx0,map_zero,zero_pow (pow_pos hp _).ne']
  have hpow (n : ℕ) : x^((q^m)^n) = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,hx]
  have he : x^(t^m) = x := by
    unfold t
    rw [hcard,← pow_mul,mul_comm,pow_mul,hpow]
  have hu : x^(t^m-1) = 1 := by
    apply mul_right_cancel₀ hx0
    rw [← pow_succ,Nat.sub_add_cancel (pow_pos hp _),one_mul,he]
  obtain ⟨y,hy,_⟩ := C.local_root (natCast_card_pow_sub_one_ne_zero (K:=F) (NeZero.ne m)) hu
  have hv : y^(t^m-1) = 1 := C.j.injective (by
    change C.j (y^(t^m-1)) = C.j 1
    rw [map_pow,← hy,← map_pow,hu,map_one,map_one])
  let n : ℕ+ := ⟨m,NeZero.pos m⟩
  have hd : ((deg F E m g).val : ZMod n) = unramifiedCoord F g n := by
    rw [← proj_toAdd_unramifiedDegree]
    exact ZMod.natCast_zmod_val _
  have hh := (natCast_eq_unramifiedCoord_iff_forall g n _).mp hd y hv
  apply C.B.injective
  rw [C.comm g x y hy,map_pow,hy,hh,map_pow]

variable (k : Type) [Field k] [Finite k] [Algebra k K] [GroundTheory.FunctionField.IsFunctionField k K]

theorem norm_degree (v : FinPrime K) :
    norm v = Nat.card k ^ (intrinsicPrime k v).deg := by
  let u := intrinsicPrime k v
  letI : Fintype k := Fintype.ofFinite k
  letI : Finite u.ResidueField := Module.finite_of_finite k
  letI : Fintype u.ResidueField := Fintype.ofFinite _
  change Nat.card u.ResidueField = Nat.card k ^ Module.finrank k u.ResidueField
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k)]

include C in
theorem residue_card :
    Nat.card 𝓀[F] = Nat.card k ^ (intrinsicPrime k a.v).deg :=
  C.norm_eq.symm.trans (norm_degree k a.v)

#print axioms constant_action
#print axioms residue_card
end GlobalProof.FF.Brauer
end
