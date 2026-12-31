module

public import Unconditional.ExtensionAlignment
public import NewProof.SelmerLaws

@[expose] public section


/-!
# Shapiro's map for the kernel of localization

Local vanishing downstairs implies local vanishing upstairs. All
conjugations are retained in the argument, including the independent
conjugations in the definition of the local restriction maps.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Shapiro
set_option maxHeartbeats 1600000
set_option maxRecDepth 13500
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Field F] {p : ℕ} {S : Finset (FinPrime K)}
  {J : Subgroup ((places K).group S)} {V : Type} {R : Type} [CommRing R]
  (M : Model F K p J) (cmp : Compatible M)
  (W : Cosets ((places K).group S) ((places M.E).group M.T))
  (hi : ∀ h, W.i h = (M.e h).val)
  (A : Selmer.Action R ((places M.E).group M.T))
  {a : V → Point K} {l : ∀ i, D (a i) →* (places K).group S}
  (hl : ∀ i, Continuous (l i)) (b : Alignment a l)
local notation "Y" => GlobalProof.FF.places K
local notation "Z" => GlobalProof.FF.places M.E
local notation "P" => Shapiro.Cosets.ind W A
local notation "L" => place (Z) M.T (fun _ => 1)
local notation "hL" => NewProof.Selmer.Standard.continuous (Z) M.T (fun _ => 1)

include cmp hi b in
theorem kernel_map (x : (P).H2) (hx : loc₂ l hl (P) x = 0) :
    loc₂ L hL A (W.take2 A x) = 0 := by
  funext w
  obtain ⟨v,t,u,hu,eq⟩ := cmp.local_image w
  obtain ⟨i,rfl⟩ := b.e.surjective v
  let d := (b.u i).comp u
  have hd : Continuous d := (b.cu i).comp hu
  have h : (P).res2 (l i) (hl i) x = 0 := congrFun hx i
  apply evaluate_zero W A x (L w) (hL w)
  apply conjugate_zero (P) x _ _ _ _ (b.t i * t⁻¹) _ (precompose _ _ _ _ d hd h)
  intro g
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,hi]
  change l i (b.u i (u g)) * _ = _ * (M.e ((Z).localMap M.T w.val 1 g)).val
  rw [(Z).local_apply,map_one,one_mul,inv_one,mul_one]
  change _ = _ * (M.e ((Z).proj M.T g.val)).val
  rw [eq,b.conjugate]
  group

include cmp hi b in
theorem kernel_card [Finite (loc₂ L hL A).ker] :
    Nat.card (loc₂ l hl (P)).ker ≤ Nat.card (loc₂ L hL A).ker := by
  let α : (loc₂ l hl (P)).ker → (loc₂ L hL A).ker :=
    fun x => ⟨W.take2 A x.val,kernel_map M cmp W hi A hl b x.val x.property⟩
  exact Nat.card_le_card_of_injective α fun _ _ h =>
    Subtype.ext (W.injective2 A (congrArg Subtype.val h))

#print axioms kernel_card
end GlobalProof.FF.Extension
end
