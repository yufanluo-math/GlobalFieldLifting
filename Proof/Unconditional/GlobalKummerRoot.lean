module

public import NewProof.MovingNumberRoots
public import GlobalProof.CompactGalois

@[expose] public section


/-!
# Kummer coordinates for the absolute group

The closure is an algebraic closure and the base need not be perfect.
A chosen primitive root in the base identifies the values of a Kummer
character with ℤ/p.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof.Moving.Number
set_option maxHeartbeats 950000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 90000
set_option Elab.async false

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  {p : ℕ} [Fact p.Prime] {ζ : F} (hz : IsPrimitiveRoot ζ p)

def root (hz : IsPrimitiveRoot ζ p) (i : ZMod p) : Eˣ :=
  (roots (hz.map_of_injective (algebraMap F E).injective) i).toMul

theorem root_inj : Function.Injective (root (E := E) hz) :=
  fun _ _ h => roots_inj _ (Additive.toMul.injective h)

theorem root_val (i : ZMod p) : (root (E := E) hz i).val = algebraMap F E ζ ^ i.val :=
  roots_val _ _

theorem root_zero : root (E := E) hz 0 = 1 := by
  apply Units.ext
  rw [root_val,ZMod.val_zero,pow_zero,Units.val_one]

theorem root_add (i j : ZMod p) : root (E := E) hz (i+j) = root hz i * root hz j :=
  congrArg Additive.toMul (map_add (roots (hz.map_of_injective (algebraMap F E).injective)) i j)

theorem root_pow (i : ZMod p) : (root (E := E) hz i).val ^ p = 1 := by
  rw [root_val,pow_right_comm,← map_pow,hz.pow_eq_one,map_one,one_pow]

theorem root_fixed (i : ZMod p) (g : Gal(E/F)) :
    g (root hz i).val = (root hz i).val := by
  rw [root_val,map_pow,AlgEquiv.commutes]

theorem root_full {x : E} (hx : x^p = 1) : ∃ i : ZMod p, (root hz i).val = x := by
  obtain ⟨i,_,hi⟩ := (hz.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one hx
  exact ⟨i,(roots_cast _ i).trans hi⟩

theorem root_ratio {x : Fˣ} {b : E} (hb : b^p = algebraMap F E x.val) (g : Gal(E/F)) :
    ∃ i : ZMod p, (root hz i).val = g b / b := by
  apply root_full
  rw [div_pow,← map_pow,hb,g.commutes,div_self ((map_ne_zero _).mpr x.ne_zero)]

omit [Fact p.Prime] in
theorem nonzero {n : ℕ} (hn : 0 < n) {x : Fˣ} {b : E} (hb : b^n = algebraMap F E x.val) :
    b ≠ 0 := by
  rintro rfl
  exact ((map_ne_zero _).mpr x.ne_zero) (hb.symm.trans (zero_pow hn.ne'))

include hz in
theorem ratio_eq {x : Fˣ} {b d : E}
    (hb : b^p = algebraMap F E x.val) (hd : d^p = algebraMap F E x.val) (g : Gal(E/F)) :
    g b / b = g d / d := by
  have he : (b/d)^p = 1 := by
    rw [div_pow,hb,hd,div_self ((map_ne_zero _).mpr x.ne_zero)]
  obtain ⟨i,hi⟩ := root_full hz he
  have fix : g (b/d) = b/d := by rw [← hi,root_fixed]
  have nb := nonzero (Fact.out : p.Prime).pos hb
  have nd := nonzero (Fact.out : p.Prime).pos hd
  rw [map_div₀,div_eq_div_iff ((map_ne_zero _).mpr nd) nd] at fix
  rw [div_eq_div_iff nb nd,mul_comm (g d)]
  exact fix

variable [IsAlgClosure F E]

theorem root_exists (x : Fˣ) : ∃ b : E, b^p = algebraMap F E x.val := by
  letI : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  exact IsAlgClosed.exists_pow_nat_eq _ (Fact.out : p.Prime).pos

def character (hz : IsPrimitiveRoot ζ p) (x : Fˣ) (g : Gal(E/F)) : ZMod p :=
  (root_ratio hz (root_exists (p := p) (E := E) x).choose_spec g).choose

theorem character_spec (x : Fˣ) (g : Gal(E/F)) {b : E} (hb : b^p = algebraMap F E x.val) :
    (root hz (character hz x g)).val = g b / b :=
  (root_ratio hz (root_exists (p := p) (E := E) x).choose_spec g).choose_spec.trans
    (ratio_eq hz (root_exists x).choose_spec hb g)

theorem character_eq_zero_iff (x : Fˣ) (g : Gal(E/F)) {y : E}
    (hy : y^p = algebraMap F E x.val) : character hz x g = 0 ↔ g y = y := by
  rw [← (root_inj (E := E) hz).eq_iff,root_zero,← Units.val_inj,Units.val_one,
    character_spec hz x g hy,div_eq_one_iff_eq (nonzero (Fact.out : p.Prime).pos hy)]

theorem character_lc (x : Fˣ) : IsLocallyConstant (character (E := E) hz x) := by
  obtain ⟨b,hb⟩ := root_exists (E := E) (p := p) x
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(gal_eval_lc F b).eventually_eq g] with h hh
  apply root_inj (E := E) hz
  apply Units.ext
  rw [character_spec hz x h hb,character_spec hz x g hb,hh]

theorem character_mul (x : Fˣ) (g h : Gal(E/F)) :
    character hz x (g*h) = character hz x g + character hz x h := by
  obtain ⟨b,hb⟩ := root_exists (E := E) (p := p) x
  have nb := nonzero (Fact.out : p.Prime).pos hb
  apply root_inj (E := E) hz
  apply Units.ext
  rw [root_add,Units.val_mul,character_spec hz x _ hb,character_spec hz x g hb,
    ← root_fixed hz _ g,character_spec hz x h hb,map_div₀]
  change g (h b) / b = g b / b * (g (h b) / g b)
  rw [div_mul_div_comm,mul_comm b, mul_div_mul_left _ _ ((map_ne_zero _).mpr nb)]

theorem character_prod (x y : Fˣ) (g : Gal(E/F)) :
    character hz (x*y) g = character hz x g + character hz y g := by
  obtain ⟨b,hb⟩ := root_exists (E := E) (p := p) x
  obtain ⟨d,hd⟩ := root_exists (E := E) (p := p) y
  have eq : (b*d)^p = algebraMap F E (x*y).val := by
    rw [mul_pow,hb,hd,Units.val_mul,map_mul]
  apply root_inj (E := E) hz
  apply Units.ext
  rw [root_add,Units.val_mul,character_spec hz _ g eq,character_spec hz x g hb,
    character_spec hz y g hd,div_mul_div_comm,map_mul]

theorem character_div (x y : Fˣ) (g : Gal(E/F)) :
    character hz (x/y) g = character hz x g - character hz y g := by
  rw [eq_sub_iff_add_eq,← character_prod,div_mul_cancel]
end GlobalProof.FF.Kummer
end
