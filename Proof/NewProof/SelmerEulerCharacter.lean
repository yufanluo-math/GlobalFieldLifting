module

public import NewProof.SelmerCharacters
public import NewProof.MovingNumberCancel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Character orders in the exact Poitou–Tate sequence

Restriction to a subgroup of the local tuple becomes an orthogonal
kernel after dualizing the quotient.
-/
noncomputable section
namespace NewProof.Selmer.Standard
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X]
abbrev Char (X : Type) [AddCommGroup X] := X →+ RationalCircle

omit [Finite X] in
theorem eval_inj : Function.Injective (AddMonoidHom.eval : X →+ Char (Char X)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  by_contra hn
  obtain ⟨f,hf⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hn
  exact hf (DFunLike.congr_fun h f)

theorem char_finite (X : Type) [AddCommGroup X] [Finite X] : Finite (Char X) := by
  obtain ⟨e⟩ := char_embedding X
  exact Finite.of_injective e e.injective

theorem char_card (X : Type) [AddCommGroup X] [Finite X] : Nat.card (Char X) = Nat.card X := by
  have := char_finite X
  obtain ⟨e⟩ := char_embedding X
  obtain ⟨d⟩ := char_embedding (Char X)
  exact Nat.le_antisymm (Nat.card_le_card_of_injective e e.injective)
    (Nat.card_le_card_of_injective _ (d.injective.comp eval_inj))

theorem orthogonal_order (b : Y →+ Char X) (L : AddSubgroup Y)
    (A : AddSubgroup X) (orth : ∀ x, x ∈ A ↔ ∀ y ∈ L, b y x = 0) :
    Nat.card (Char X ⧸ L.map b) = Nat.card A := by
  let N := L.map b
  let q := QuotientAddGroup.mk' N
  have surj := QuotientAddGroup.mk'_surjective N
  let E := (AddMonoidHom.eval : X →+ Char (Char X))
  let t := fun x : A => QuotientAddGroup.lift N (E x.val) (by
    rintro _ ⟨y,hy,rfl⟩
    exact (orth _).mp x.property y hy)
  have bij : Function.Bijective t := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply eval_inj
      exact AddMonoidHom.ext fun f => DFunLike.congr_fun he (q f)
    · intro ψ
      obtain ⟨x,hx⟩ := NewProof.Moving.Number.finite_bidual X (ψ.comp q)
      have mem : x ∈ A := by
        apply (orth _).mpr
        intro y hy
        have e : q (b y) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,hy,rfl⟩
        exact (show b y x = ψ (q (b y)) from DFunLike.congr_fun hx (b y)).trans
          (by rw [e,map_zero])
      refine ⟨⟨x,mem⟩,AddMonoidHom.ext ?_⟩
      intro f
      obtain ⟨f,rfl⟩ := surj f
      exact DFunLike.congr_fun hx f
  have := char_finite X
  have : Finite (Char X ⧸ N) := Finite.of_surjective q surj
  exact ((Nat.card_congr (Equiv.ofBijective t bij)).trans (char_card _)).symm

#print axioms orthogonal_order
end NewProof.Selmer.Standard
