module

public import Unconditional.ExtensionAlignment

@[expose] public section


/-!
# Labeling local coordinates by primes upstairs

The local embedding is conjugate to the base embedding by t. Thus
one first multiplies a coset representative by t, and then takes the
prime label from the extension.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Shapiro
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Field F] {p : ℕ} {S : Finset (FinPrime K)}
  {J : Subgroup ((places K).group S)} {V : Type}
  (M : Model F K p J) (cmp : Compatible M)
  (W : Cosets ((places K).group S) ((places M.E).group M.T))
  (hi : ∀ h, W.i h = (M.e h).val)
  {a : V → Point K} {l : ∀ i, D (a i) →* (places K).group S}
  (b : Alignment a l)

include cmp hi b in
theorem coordinate_labels : ∃ mark : V → W.X → M.T,
    ∀ i j x y, mark i x = mark j y → i = j ∧ ∃ g : D (a i), W.shift (l i g) x = y := by
  obtain ⟨label,hl⟩ := cmp.orbits
  refine ⟨fun i x => label (b.e i) (W.r x * b.t i),?_⟩
  intro i j x y hm
  obtain ⟨eq,r,g,h⟩ := hl _ _ _ _ hm
  obtain rfl := b.e.injective eq
  refine ⟨rfl,b.u i g,?_⟩
  suffices W.q (W.r y) = W.q (W.r x * l i (b.u i g)) by
    rw [W.qr] at this
    exact this.symm
  refine (W.fibers _ _).mpr ⟨M.e.symm r,?_⟩
  rw [hi,MulEquiv.apply_symm_apply,b.conjugate]
  apply mul_right_cancel (b := b.t i)
  rw [mul_assoc,mul_assoc,inv_mul_cancel_right,← mul_assoc,← mul_assoc]
  rwa [← mul_assoc] at h

#print axioms coordinate_labels
end GlobalProof.FF.Extension
end
