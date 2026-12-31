module

public import NewProof.LocalPresentation
public import NewProof.LocalSites
public import NewProof.InertiaLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Transfer the tame and unramified presentations along the chosen
identification with an actual subgroup of the absolute Galois group. -/
noncomputable section
namespace NewProof.Local
open Mixed
variable {G H E : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group E]
  {φ τ : H} {q p : ℕ}

def transportTame (D : Mixed.Tame H φ τ q) (e : H ≃* G) (he : Continuous e)
    (he' : Continuous e.symm) : Mixed.Tame G (e φ) (e τ) q where
  W := D.W.map e.toMonoidHom
  wild := by
    rintro U _ _ A ha _ ⟨x,hx,rfl⟩
    exact D.wild (A.comp e.toMonoidHom) (ha.comp_continuous he) x hx
  realize := by
    intro U _ _ F T h
    obtain ⟨A,ha,hw,hf,ht⟩ := D.realize F T h
    refine ⟨A.comp e.symm.toMonoidHom,ha.comp_continuous he',?_,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      change A (e.symm (e x)) = 1
      rw [e.symm_apply_apply]
      exact hw hx
    · change A (e.symm (e φ)) = F
      rw [e.symm_apply_apply,hf]
    · change A (e.symm (e τ)) = T
      rw [e.symm_apply_apply,ht]
  unique := by
    intro U _ _ A B ha hb hw hw' hf ht
    have h := D.unique (A.comp e.toMonoidHom) (B.comp e.toMonoidHom)
      (ha.comp_continuous he) (hb.comp_continuous he)
      (fun x hx => hw ⟨x,hx,rfl⟩) (fun x hx => hw' ⟨x,hx,rfl⟩) hf ht
    apply MonoidHom.ext
    intro g
    obtain ⟨x,rfl⟩ := e.surjective g
    exact DFunLike.congr_fun h x

variable {I : Subgroup H} (P : Presentation I φ τ q)
include P in
theorem Presentation.relation_in_p_group (hp : p.Coprime q)
    (hE : IsPGroup p E) (f : H →* E) (hf : IsLocallyConstant f) (z : ℤ) :
    f (φ*τ^z) * f τ = (f τ)^q * f (φ*τ^z) := by
  obtain ⟨a,ha⟩ := hE (f (φ*τ*φ⁻¹/(τ^q)))
  obtain ⟨b,hb⟩ := P.wild_order f hf _ P.relation
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [(hp.pow a b).gcd_eq_one] at hd
  have he := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
  rw [map_div,map_mul,map_mul,map_inv,map_pow,div_eq_one,mul_inv_eq_iff_eq_mul] at he
  rw [map_mul,map_zpow,mul_assoc,((Commute.refl (f τ)).zpow_left z).eq,← mul_assoc,he,mul_assoc]

variable {B L : Type} (X : Sites G L B) (b : B)
  (e : H ≃* X.decomp b) (he : Continuous e) (he' : Continuous e.symm)
  (hI : ∀ x, (e x).val ∈ X.inertia b ↔ x ∈ I)
  (hφ : e φ = Mixed.localFrob X b) (hτ : e τ = Mixed.localTame X b)

def transportPrime (D : Mixed.Tame H φ τ q) (hp : p.Coprime q)
    (hw : D.W ≤ I) (e : H ≃* X.decomp b) (he : Continuous e) (he' : Continuous e.symm)
    (hI : ∀ x, (e x).val ∈ X.inertia b ↔ x ∈ I)
    (hφ : e φ = Mixed.localFrob X b) (hτ : e τ = Mixed.localTame X b) :
    Mixed.PrimeData X b p q := by
  let d := transportTame D e he he'
  have h : ∀ g ∈ d.W, (g:G) ∈ X.inertia b := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hI x).mpr (hw hx)
  have t : ∃ d : Mixed.Tame (X.decomp b) (Mixed.localFrob X b) (Mixed.localTame X b) q,
      ∀ g ∈ d.W, (g:G) ∈ X.inertia b := by
    rw [← hφ,← hτ]
    exact ⟨d,h⟩
  exact ⟨hp,t.choose,t.choose_spec⟩

include he he' hI hφ in
theorem transportFree (u : Unramified I φ) : Inertia.UnramifiedFree X b := by
  constructor
  · intro U _ _ x
    obtain ⟨f,hf,hu,hx⟩ := u.finite x
    refine ⟨f.comp e.symm.toMonoidHom,hf.comp_continuous he',?_,?_⟩
    · intro g hg
      exact hu ((hI (e.symm g)).mp (by rw [e.apply_symm_apply]; exact hg))
    · change f (e.symm (Mixed.localFrob X b)) = x
      rw [← hφ,e.symm_apply_apply,hx]
  · intro U _ _ A C ha hc hu hv heq
    have h := u.unique (A.comp e.toMonoidHom) (C.comp e.toMonoidHom)
      (ha.comp_continuous he) (hc.comp_continuous he)
      (fun x hx => hu _ ((hI x).mpr hx)) (fun x hx => hv _ ((hI x).mpr hx))
      (by change A (e φ) = C (e φ); rw [hφ]; exact heq)
    apply MonoidHom.ext
    intro g
    obtain ⟨x,rfl⟩ := e.surjective g
    exact DFunLike.congr_fun h x

end NewProof.Local
