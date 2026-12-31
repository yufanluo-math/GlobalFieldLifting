module

public import GlobalProof.Conjugation
public import GlobalProof.Frob
public import NewProof.SelmerFrobenius
public import NewProof.SelmerPrimaryPrime
public import NewProof.SelmerPrimaryTame
public import NewProof.SelmerSite

@[expose] public section


/-!
# Auxiliary primes on the complete curve

The initial support is allowed to grow. At each new prime the arithmetic
Frobenius may be conjugated, and the chosen tame generator is taken at
the fixed prolongation. All local degree corrections vanish.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Selmer
set_option maxRecDepth 9500
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 85000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

def kind (_ : FinPrime K) : PlaceKind := .finiteAway

theorem signature (S₀ : Finset (FinPrime K)) : Triples.Setup.FixedSeed.Signature S₀ kind :=
  ⟨rfl,fun _ _ => rfl⟩

namespace Frame
variable (M : Frame K) (c : Cross K p) (T : Transitive K)
  (C : FrobeniusClasses K) (S₀ : Finset (FinPrime K))

def primaryAt (v : FinPrime K) : Selmer.Presentation ((places K).inertia v) p (norm v) := by
  let a := base v
  let : CompactSpace (D a) := decomposition_compact K a.w
  let : TotallyDisconnectedSpace Γ := ag_totallyDisconnected K
  exact {
    φ := M.φ a
    τ := M.τ a
    P := Primary.kernel (M.tame a) p
    normal := Primary.normal (M.tame a) (I_normal a) (M.wildNormal a) p
    prime := Primary.pro_prime_to (M.tame a) (M.wildNormal a) (M.coprime a.v c.pos c.ne)
    tame := Primary.tame (M.tame a) (M.degree a) p
    inertia := Primary.inertia (M.tame a) p
  }

def arithmetic : (places K).Arithmetic S₀ ε where
  norm := norm
  model v _ := M.primaryAt c v
  norm_eq v _ := cyclo_frob c (base v) _ (M.frobenius (base v))
  chebotarev := by
    intro S _ E _ _ f lc x
    obtain ⟨a,hv,hi,y,hy,he⟩ := exact_frob C f lc x S
    obtain ⟨g,hg⟩ := T (base a.v) a rfl
    refine ⟨a.v,hv,g,?_⟩
    let z := conj hg (M.φ (base a.v))
    have hz : ArithmeticFrobenius a z := conj_frob hg rfl _ (M.frobenius (base a.v))
    have hd : f (z.val / y.val) = 1 := hi _ (same_frob hz hy)
    rw [map_div,div_eq_one,he] at hd
    exact hd

lemma outside : ∀ v ∉ S₀, ∀ x ∈ (places K).inertia v, ∃ b, M.sites.prime b = v ∧
    ∃ g, g * (places K).loc v x * g⁻¹ ∈ M.sites.inertia b := by
  intro v _ x hx
  refine ⟨(base v,0),rfl,1,?_⟩
  rw [one_mul,inv_one,mul_one]
  exact ⟨x,hx,rfl⟩

include T in
lemma maps : ∀ b, ∃ g, ∃ f : localGroup (M.sites.prime b) →* M.sites.decomp b,
    Function.Surjective f ∧ Continuous f ∧ ∀ x, (f x).val =
      g * (places K).loc (M.sites.prime b) x * g⁻¹ := by
  intro b
  obtain ⟨g,hg⟩ := T (base b.1.v) b.1 rfl
  exact ⟨g,conj hg,conj_surj hg,conj_cont hg,fun _ => rfl⟩

include T in
theorem supported {H : Type} [Group H] {A : Γ →* H} {S : Finset (FinPrime K)}
    (h : (places K).Supported S A) : M.sites.Supported S A := by
  intro b hv x hx
  obtain ⟨g,y,⟨z,hz,rfl⟩,rfl⟩ := M.inertia_conj T (base b.1.v,0) b rfl x hx
  have he : A z.val = 1 := h b.1.v hv z hz
  change A (g * z.val * g⁻¹) = 1
  rw [map_mul,map_mul,map_inv,he,mul_one,mul_inv_cancel]

#print axioms primaryAt
#print axioms arithmetic
#print axioms maps
#print axioms supported
end Frame
end GlobalProof.FF
end
