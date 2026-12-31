module

public import NewProof.TowerTeich
public import NewProof.TowerWindowIso

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Fix all coefficient fields before using any global approximation.
The integer s is the chosen lower level minus one. The subsequent
extension depends only on the precision required for the window. -/
noncomputable section
namespace NewProof.Tower
open IsLocalRing LiftingCharZero.PadicFixedDeterminant LiftingAudit NewProof.Framed
open scoped Padic
set_option maxRecDepth 4400
set_option maxHeartbeats 3000000

variable {p s d h : ℕ} [Fact p.Prime] {L A : Type} [Field L] [Finite L] [CharP L p]
    [Field A] [Algebra (wittBaseField p L) A] {z z₀ : A}
local notation "W" => WittVector p L
local notation "Q" => wittBaseField p L
local notation "O[" D "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L D)
local notation "inc[" D "]" => wittFiniteExtension_integerMap433 p L D
variable {E D : Type} [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]

local notation "F" => WittFiniteSpectralCarrier433 p L E
open LiftingAudit.WittFractionPadicBase

theorem root (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L] [CharP L p] (s : ℕ) :
    ∃ z : AlgebraicClosure (wittBaseField p L), IsPrimitiveRoot z (p^(s+1)) := by
  obtain ⟨D,df,dc,da,dm,ζ,hζ⟩ := field_level p L (r:=s+1) (by omega)
  let i : D →ₐ[wittBaseField p L] AlgebraicClosure (wittBaseField p L) := IsAlgClosed.lift
  exact ⟨i ζ,hζ.1.map_of_injective i.injective⟩

open NewProof.Bootstrap
variable (p L s)
local notation "A₀" => AlgebraicClosure (wittBaseField p L)

theorem pair (hh : 2 ≤ h) :
    ∃ (D E : Type) (_ : Field D) (_ : CharZero D) (_ : Algebra Q D) (_ : Module.Finite Q D)
      (_ : Field E) (_ : CharZero E) (_ : Algebra Q E) (_ : Module.Finite Q E)
      (r : ℕ) (z z' : A₀) (U : Layer p s L z D) (V : Layer p r L z' E)
      (B : Parameters O[E] V.π p (r+1) h),
      letI := V.dvr
      ∃ M : DeepMap B O[D], M.ext = U.sec.symm.trans V.sec ∧
        ∀ a : W, M.g (inc[D] a) = inc[E] a := by
  obtain ⟨z,hz⟩ := root p L s
  obtain ⟨D,df,dc,da,dm,⟨U⟩⟩ := layer (L:=L) hz
  obtain ⟨d,hd,he,hlt⟩ := choose_depth p h h
  obtain ⟨z',hz',eq⟩ := existsCompatiblePrimitivePrimePowerRoot433 A₀ p s d z hz
  rw [show s+1+d = s+d+1 by omega] at hz'
  obtain ⟨E,ef,ec,ea,em,⟨V⟩⟩ := layer (L:=L) hz'
  let : IsDiscreteValuationRing O[E] := V.dvr
  have he' := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left d s)
  obtain ⟨B⟩ := parameters V.ir V.prim hh (he.trans (Nat.le_add_left d s))
    (hlt.le.trans (Nat.mul_le_mul_right (p-1) he'))
  exact ⟨D,E,df,dc,da,dm,ef,ec,ea,em,s+d,z,z',U,V,B,U.extension V eq B hd⟩

#print axioms pair
end NewProof.Tower
end
