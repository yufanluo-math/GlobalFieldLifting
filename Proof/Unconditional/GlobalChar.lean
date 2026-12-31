module

public import NewProof.SelmerCompactSequence

@[expose] public section


/-!
# Duality and one step of an exact sequence

Pair the image of the connecting map against its dual degree-zero term.
This argument applies both to ordinary local cohomology and to compact
cohomology. It does not require splitting any coefficient sequence.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {X Y D U V Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup D]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup Z]

theorem mem_range (s : X →+ Y) (y : Y)
    (h : ∀ f : Char Y, (∀ x, f (s x) = 0) → f y = 0) : ∃ x, s x = y := by
  by_contra hn
  let q := QuotientAddGroup.mk' s.range
  have ne : q y ≠ 0 := fun eq => hn ((QuotientAddGroup.eq_zero_iff _).mp eq)
  obtain ⟨f,hf⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ne
  exact hf (h ((f : Char (Y ⧸ s.range)).comp q) fun x =>
    (congrArg (f : Char (Y ⧸ s.range))
      (show q (s x) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩)).trans (map_zero _))

def pull (s : X →+ Y) : Char Y →+ Char X :=
  AddMonoidHom.mk' (fun f => f.comp s) (fun _ _ => rfl)

theorem extend_char [Finite X] (s : X →+ Y) (hs : Function.Injective s) :
    Function.Surjective (pull s) := by
  intro f
  apply mem_range
  intro t ht
  obtain ⟨x,hx⟩ := NewProof.Moving.Number.finite_bidual X t
  have e : s x = 0 := by
    apply eval_inj
    apply AddMonoidHom.ext
    intro w
    change w (s x) = w 0
    rw [map_zero]
    exact (DFunLike.congr_fun hx (pull s w)).trans (ht w)
  have ex : x = 0 := hs (e.trans (map_zero s).symm)
  exact (DFunLike.congr_fun hx f).symm.trans ((congrArg f ex).trans (map_zero _))

variable (P : X →+ Char U) (Q : Y →+ Char V) (s : X →+ Y) (d : V →+ U) (c : D →+ V)
  (hinj : Function.Injective P.flip) (hperf : Function.Bijective Q.flip)
  (adj : ∀ x v, Q (s x) v = P x (d v)) (ex : Function.Exact c d)

include hinj hperf adj ex in
theorem exact_pair : Function.Exact s ((pull c).comp Q) := by
  intro y
  constructor
  · intro hy
    apply mem_range
    intro f hf
    obtain ⟨v,rfl⟩ := hperf.2 f
    have h : d v = 0 := hinj (by
      apply AddMonoidHom.ext
      intro x
      rw [map_zero]
      exact (adj x v).symm.trans (hf x))
    obtain ⟨z,rfl⟩ := (ex v).mp h
    exact DFunLike.congr_fun hy z
  · rintro ⟨x,rfl⟩
    apply AddMonoidHom.ext
    intro z
    change Q (s x) (c z) = 0
    rw [adj,(ex _).mpr ⟨z,rfl⟩,map_zero]

include hinj hperf adj ex in
theorem pair_tail (r : Y →+ Z) (onto : Function.Surjective r)
    (ker : Function.Exact s r) :
    ∃ w : Z →+ Char D, Function.Injective w ∧
      (Function.Injective c → Finite D → Finite V → Function.Surjective w) := by
  let b := (pull c).comp Q
  have exactb := exact_pair P Q s d c hinj hperf adj ex
  choose l hl using onto
  have ev (y : Y) : b (l (r y)) = b y := by
    rw [← sub_eq_zero,← map_sub]
    exact (exactb _).mpr ((ker _).mp (by rw [map_sub,hl,sub_self]))
  let w : Z →+ Char D := AddMonoidHom.mk' (fun z => b (l z)) (by
    intro u v
    have h := ev (l u + l v)
    rwa [map_add,hl,hl,map_add] at h)
  have hw (x : Y) : w (r x) = b x := ev x
  refine ⟨w,(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro z hz
    have onto : Function.Surjective r := fun t => ⟨l t,hl t⟩
    obtain ⟨x,rfl⟩ := onto z
    rw [hw] at hz
    exact (ker _).mpr ((exactb _).mp hz)
  · intro hc _ _ f
    obtain ⟨g,hg⟩ := extend_char c hc f
    obtain ⟨y,hy⟩ := (left_perfect _ hperf).2 g
    exact ⟨r y,(hw y).trans ((congrArg (pull c) hy).trans hg)⟩

#print axioms pair_tail
end GlobalProof.FF.GlobalLong
end
