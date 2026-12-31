module

public import NewProof.SelmerCharacters
public import NewProof.SelmerPrimeIdeal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A balanced scalar duality for the gain estimate

The auxiliary scalar character used to count the gain need not be
the same character as the local Tate pairing. A character which is
nonzero on the last power of the uniformizer suffices.
-/

noncomputable section
namespace NewProof.Selmer
open IsDiscreteValuationRing

variable {A : Type} [CommRing A]

def multiplicationCharacter (c : A →+ RationalCircle) : A →+ (A →+ RationalCircle) :=
  AddMonoidHom.mk' (fun a => c.comp (AddMonoidHom.mulLeft a)) (by
    intro a b
    exact AddMonoidHom.ext (fun x => by
      change c ((a+b)*x) = c (a*x) + c (b*x)
      rw [add_mul,map_add]))

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {π : R} {m W : ℕ}

/-- Every nonzero element generates a submodule meeting the chosen
socle vector itself. -/
lemma reaches_socle (hπ : Irreducible π) (x : Coeff π (m+1)) (hx : x ≠ 0) :
    ∃ r : R, r • x = Ideal.Quotient.mk ((Ideal.span {π} : Ideal R)^(m+1)) (π^m) := by
  have nz : trunc π (le_refl (m+1)) x ≠ 0 := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hx
  let M := Submodule.span R {x}
  obtain ⟨u,hu,eq⟩ := ideal_of_detected hπ (le_refl (m+1)) M x
    (Submodule.subset_span rfl) nz
  apply Submodule.mem_span_singleton.mp
  change _ ∈ M
  rw [eq]
  let mk := ((Ideal.span {π} : Ideal R)^(m+1)).mkQ
  refine ⟨mk (π^(m-u)),Submodule.mem_top,?_⟩
  change π^u • mk (π^(m-u)) = mk (π^m)
  rw [← map_smul,smul_eq_mul,← pow_add,Nat.add_sub_of_le hu]

lemma socle_ne_zero (hπ : Irreducible π) (m : ℕ) :
    Ideal.Quotient.mk ((Ideal.span {π} : Ideal R)^(m+1)) (π^m) ≠ 0 := by
  rw [ne_eq,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,← addVal_le_iff_dvd,hπ.addVal_pow,hπ.addVal_pow]
  exact not_le.mpr (by exact_mod_cast Nat.lt_succ_self m)

theorem balanced_duality (hπ : Irreducible π) (pos : 0 < W) [Finite (Coeff π W)] :
    ∃ trace : Coeff π W ≃+ (Coeff π W →+ RationalCircle),
      ∀ (r : R) x y, trace (r • x) y = trace x (r • y) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨c,nonzero⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (socle_ne_zero hπ m)
  let χ : Coeff π (m+1) →+ RationalCircle := c
  let pair := multiplicationCharacter χ
  have inj : Function.Injective pair := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    obtain ⟨r,hr⟩ := reaches_socle hπ x hn
    have eq : χ (x * algebraMap R (Coeff π (m+1)) r) = 0 :=
      DFunLike.congr_fun hx (algebraMap R (Coeff π (m+1)) r)
    rw [mul_comm, ← Algebra.smul_def,hr] at eq
    exact nonzero eq
  refine ⟨AddEquiv.ofBijective pair (character_perfect pair inj),?_⟩
  intro r x y
  change χ ((r • x) * y) = χ (x * (r • y))
  rw [smul_mul_assoc,mul_smul_comm]

#print axioms reaches_socle
#print axioms balanced_duality
end NewProof.Selmer
