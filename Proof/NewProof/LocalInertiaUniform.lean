module

public import NewProof.LocalInertiaRank
public import NewProof.AuxTameAdic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! One common denominator from the inertia tuple alone controls the
whole saturated lattice. This gives uniformity over all Frobenius
matrices inducing the prescribed action on inertia. -/
noncomputable section
namespace NewProof.Local.Inertia
open Matrix AuxTame

variable {R ι β : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
  {A : β → GL ι R} {X Y : GL ι R} {π : R} {w r t : ℕ}
local notation "M" => Matrix ι ι R

theorem inertia_denominator [IsDiscreteValuationRing R] (hp : π ≠ 0) (A : β → GL ι R) :
    ∃ t, Clears π (boundary A).range t := by
  have : Module.Finite R (sat π (boundary A).range) := sat_finite hp _
  exact exists_clears _ _

theorem full_denominator (hp : π ≠ 0) (ht : Clears π (boundary A).range t)
    (hx : Normalizes A X) : Clears π (raw A X) t := by
  intro z hz
  obtain ⟨m,hm⟩ := hz
  obtain ⟨B,hb,hu⟩ := mem_raw.mp hm
  have hi : (fun i => z (some i)) ∈ sat π (boundary A).range :=
    ⟨m,B,funext fun i => (hb i).symm⟩
  obtain ⟨B',hb'⟩ := ht _ hi
  refine mem_raw.mpr ⟨B',fun i => (congrFun hb' i).symm,?_⟩
  have hc : π^t • B - π^m • B' ∈ central A := by
    change boundary A _ = 0
    rw [map_sub,map_smul,map_smul,hb',sub_eq_zero]
    have he : boundary A B = π^m • (fun i => z (some i)) := funext fun i => (hb i).symm
    rw [he,smul_comm]
  have hd := (traceless A).add_mem ((traceless A).smul_mem (π^t) hu) (hx.traceless_delta hc)
  apply traceless_saturated (pow_ne_zero m hp)
  rw [map_sub,map_smul,map_smul,smul_sub,sub_add_sub_cancel] at hd
  rw [smul_sub,Pi.smul_apply,smul_comm]
  exact hd

omit [IsDomain R] in
theorem congruent_direction (ht : Clears π (raw A X) t)
    (he : red π (t+r) X = red π (t+r) Y)
    {z : Cochain (Option β) ι R} (hz : z ∈ allowed π A X) :
    ∃ z' ∈ allowed π A Y, modCochain π r z' = modCochain π r z := by
  obtain ⟨B,hb,hu⟩ := mem_raw.mp (ht _ hz)
  obtain ⟨C,hC,h₀⟩ := divided_cob he.symm B
  change delta Y B - delta X B = π^t • C at hC
  let z' : Cochain (Option β) ι R
    | none => z none + C
    | some i => z (some i)
  refine ⟨z',⟨t,mem_raw.mpr ⟨B,hb,?_⟩⟩,?_⟩
  · change π^t • (z none + C) - delta Y B ∈ traceless A
    rw [smul_add,← hC,← add_sub_assoc,add_sub_right_comm,add_sub_cancel_right]
    exact hu
  · funext i
    cases i with
    | none =>
      change readM π r (z none + C) = readM π r (z none)
      rw [map_add,h₀,add_zero]
    | some _ => rfl

theorem constant (hp : π ≠ 0) (ht : Clears π (boundary A).range t)
    (hx : Normalizes A X) (hy : Normalizes A Y)
    (he : red π (t+w) X = red π (t+w) Y) (hr : r ≤ w) :
    modCochain π r '' (allowed π A X : Set (Cochain (Option β) ι R)) =
      modCochain π r '' (allowed π A Y : Set (Cochain (Option β) ι R)) := by
  have he' := red_weaken (Nat.add_le_add_left hr t) he
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact congruent_direction (full_denominator hp ht hx) he' hz
  · rintro _ ⟨z,hz,rfl⟩
    exact congruent_direction (full_denominator hp ht hy) he'.symm hz

#print axioms full_denominator
#print axioms constant
end NewProof.Local.Inertia
