module

public import GlobalProof.ProlongTest

@[expose] public section


/-!
# Simultaneous conjugacy on a finite set

Products of residue indicators detect finite intersections of integrality
conditions and their complements. If the indicated condition holds at
one prolongation but at no conjugate of another, the minimal polynomial
of the indicator evaluated at 1 has two different residues downstairs.
The product over all roots counts multiplicities, so the ground field
need not be perfect.
-/
noncomputable section
namespace GlobalProof.FF.Prolong
open Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] {w : ValuationSubring L} {a b : L} {P Q : Prop}

/-- The residue of a is 1 if P holds, 0 otherwise. -/
def Indicator (w : ValuationSubring L) (a : L) (P : Prop) : Prop :=
  (P → a - 1 ∈ w.nonunits) ∧ (¬P → a ∈ w.nonunits)

theorem Indicator.mem (h : Indicator w a P) : a ∈ w := by
  by_cases e : P
  · simpa only [sub_add_cancel] using
      add_mem (ValuationSubring.nonunits_subset (h.1 e)) (one_mem w)
  · exact ValuationSubring.nonunits_subset (h.2 e)

theorem Indicator.neg (h : Indicator w a P) : Indicator w (1 - a) (¬P) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [show 1 - a - 1 = -a by ring]
    exact neg_mem (h.2 hp)
  · rw [← neg_sub]
    exact neg_mem (h.1 (not_not.mp hp))

theorem Indicator.mul (h : Indicator w a P) (k : Indicator w b Q) :
    Indicator w (a*b) (P ∧ Q) := by
  constructor
  · rintro ⟨hp,hq⟩
    rw [show a*b-1 = (a-1)*b + (b-1) by ring]
    exact add_mem (small_mul (h.1 hp) k.mem) (k.1 hq)
  · intro hne
    by_cases hp : P
    · rw [mul_comm]
      exact small_mul (k.2 (fun hq => hne ⟨hp,hq⟩)) h.mem
    · exact small_mul (h.2 hp) k.mem

theorem Indicator.map {x : K} (f : K →+* L) (h : Indicator (w.comap f) x P) :
    Indicator w (f x) P := by
  refine ⟨fun hp => ?_, fun hp => (small_comap f x).mp (h.2 hp)⟩
  simpa only [map_sub,map_one] using (small_comap (w:=w) f (x-1)).mp (h.1 hp)

theorem Indicator.prod (s : Multiset L) (T : L → Prop) (h : ∀ x ∈ s, Indicator w x (T x)) :
    Indicator w (s.map (1 - ·)).prod (∀ x ∈ s, ¬T x) := by
  induction s using Multiset.induction_on with
  | empty => simp [Indicator]
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    simp only [Multiset.mem_cons,forall_eq_or_imp]
    exact (h x (Multiset.mem_cons_self _ _)).neg.mul
      (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))

variable [Algebra K L] [Normal K L]

theorem finite_test (v : ValuationSubring K) (w₁ : ValuationSubring L) (s : Finset L) :
    ∃ t : L, ∀ w : ValuationSubring L, w.comap (algebraMap K L) = v →
      Indicator w t (∀ x ∈ s, x ∈ w ↔ x ∈ w₁) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun w _ => by simp [Indicator]⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha⟩ := test v x (Algebra.IsIntegral.isIntegral x)
    obtain ⟨b,hb⟩ := ih
    by_cases hx : x ∈ w₁
    · refine ⟨a*b,fun w hw => ?_⟩
      have h : Indicator w a (x ∈ w) := ha w hw
      simpa only [Finset.forall_mem_insert,hx,iff_true] using h.mul (hb w hw)
    · refine ⟨(1-a)*b,fun w hw => ?_⟩
      have h : Indicator w a (x ∈ w) := ha w hw
      simpa only [Finset.forall_mem_insert,hx,iff_false] using h.neg.mul (hb w hw)

theorem evaluate (t : L) (T : L → Prop) (h : ∀ g : Gal(L/K), Indicator w (g t) (T (g t))) :
    Indicator w (algebraMap K L ((minpoly K t).eval 1))
      (∀ x ∈ (minpoly K t).aroots L, ¬T x) := by
  have e : algebraMap K L ((minpoly K t).eval 1) = aeval (1 : L) (minpoly K t) := by
    rw [aeval_def,← eval₂_at_apply,map_one]
  rw [e,(Normal.splits (inferInstance : Normal K L) t).aeval_eq_prod_aroots_of_monic
    (minpoly.monic (Algebra.IsIntegral.isIntegral t))]
  refine Indicator.prod _ _ (fun x hx => ?_)
  obtain ⟨g,rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic t)
    (mem_aroots.mp hx).2
  exact h g

theorem finite_conjugacy (w₁ w₂ : ValuationSubring L)
    (eq : w₁.comap (algebraMap K L) = w₂.comap (algebraMap K L)) (s : Finset L) :
    ∃ g : Gal(L/K), ∀ x ∈ s, g x ∈ w₂ ↔ x ∈ w₁ := by
  obtain ⟨t,ht⟩ := finite_test (w₁.comap (algebraMap K L)) w₁ s
  have act (w : ValuationSubring L) (hw : w.comap (algebraMap K L) = w₁.comap (algebraMap K L))
      (g : Gal(L/K)) : Indicator w (g t) (∀ x ∈ s, g x ∈ w ↔ x ∈ w₁) := by
    apply Indicator.map (w:=w) g.toRingHom
    apply ht
    rw [ValuationSubring.comap_comap]
    have e : g.toRingHom.comp (algebraMap K L) = algebraMap K L := RingHom.ext g.commutes
    rw [e,hw]
  have ev := evaluate (K:=K) (w:=w₁) t (fun x => x - 1 ∈ w₁.nonunits) (fun g => by
    obtain ⟨h₁,h₂⟩ := act w₁ rfl g
    exact ⟨id, fun hn => h₂ (mt h₁ hn)⟩)
  have small := ev.2 (fun h => h t
    (mem_aroots.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral t),minpoly.aeval K t⟩)
    ((ht w₁ rfl).1 (fun _ _ => Iff.rfl)))
  rw [← small_comap,eq,small_comap] at small
  by_contra h
  have ev' := evaluate (K:=K) (w:=w₂) t (fun _ => False) (fun g =>
    ⟨False.elim, fun _ => (act w₂ eq.symm g).2 (fun e => h ⟨g,e⟩)⟩)
  have bad : (1 : L) ∈ w₂.nonunits := by
    simpa only [sub_sub_cancel] using sub_mem small (ev'.1 (fun _ _ => id))
  simp [w₂.mem_nonunits_iff] at bad

#print axioms finite_conjugacy

end GlobalProof.FF.Prolong
end
