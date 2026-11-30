import Lean

namespace A395008CubicProjection
abbrev V := Int × Int × Int

def sq (v : V) := v.1^2+v.2.1^2+v.2.2^2
def fourth (v : V) : Int :=
  5*(v.1^2*v.2.1^2+v.2.1^2*v.2.2^2+v.2.2^2*v.1^2)-(sq v)^2
def sixth (v : V) : Int :=
  1155*(v.1*v.2.1*v.2.2)^2-21*sq v*fourth v-11*(sq v)^3

def z4 (d L : Int) := 35*d^4-30*L*d^2+3*L^2
def z6 (d L : Int) := 231*d^6-315*L*d^4+105*L^2*d^2-5*L^3

/-- Central inversion does not affect these even polynomials. Four signs and
six coordinate permutations give the octahedral orbit modulo inversion. -/
def signs (f : Int → Int) (x y z : Int) :=
  f (x+y+z)+f (x+y-z)+f (x-y+z)+f (-x+y+z)
def perms (f : Int → Int → Int → Int) (v : V) :=
  let (x,y,z) := v
  f x y z + f x z y + f y x z + f y z x + f z x y + f z y x
def orbital (P : Int → Int → Int) (r v : V) :=
  perms (fun x y z => signs (fun d => P d (sq r*sq v)) (r.1*x) (r.2.1*y) (r.2.2*z)) v

set_option maxHeartbeats 2000000 in
theorem degreeFour (r v : V) : orbital z4 r v = 112*fourth r*fourth v := by
  rcases r with ⟨a,b,c⟩; rcases v with ⟨x,y,z⟩
  unfold orbital perms signs z4 fourth sq
  dsimp
  grind

set_option maxHeartbeats 5000000 in
theorem degreeSix (r v : V) : 25*orbital z6 r v = 12*sixth r*sixth v := by
  rcases r with ⟨a,b,c⟩; rcases v with ⟨x,y,z⟩
  unfold orbital perms signs z6 sixth fourth sq
  dsimp
  grind

def dot (r w : V) : Int := r.1*w.1+r.2.1*w.2.1+r.2.2*w.2.2

def orbit (v : V) : List V :=
  let (x,y,z) := v
  [
    (x,y,z),(x,y,-z),(x,-y,z),(-x,y,z),
    (x,z,y),(x,z,-y),(x,-z,y),(-x,z,y),
    (y,x,z),(y,x,-z),(y,-x,z),(-y,x,z),
    (y,z,x),(y,z,-x),(y,-z,x),(-y,z,x),
    (z,x,y),(z,x,-y),(z,-x,y),(-z,x,y),
    (z,y,x),(z,y,-x),(z,-y,x),(-z,y,x)]

theorem orbitSq {v w : V} (h : w ∈ orbit v) : sq w=sq v := by
  rcases v with ⟨x,y,z⟩
  simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold sq <;> dsimp <;> grind

private theorem orbitSum (P : Int → Int → Int) (r v : V) :
    ((orbit v).map (fun w => P (dot r w) (sq r*sq v))).sum = orbital P r v := by
  rcases v with ⟨x,y,z⟩
  simp only [orbit,orbital,perms,signs,dot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  simp only [Int.mul_neg,Int.sub_eq_add_neg]
  grind

abbrev Frame := V × V × V
def applyFrame (M : Frame) (w : V) : V := (dot M.1 w,dot M.2.1 w,dot M.2.2 w)

private theorem zonalFour (v : V) :
    z4 v.1 (sq v)+z4 v.2.1 (sq v)+z4 v.2.2 (sq v) = -14*fourth v := by
  rcases v with ⟨a,b,c⟩; unfold z4 fourth sq; dsimp; grind

private theorem zonalSix (v : V) :
    5*(z6 v.1 (sq v)+z6 v.2.1 (sq v)+z6 v.2.2 (sq v)) = 3*sixth v := by
  rcases v with ⟨a,b,c⟩; unfold z6 sixth fourth sq; dsimp; grind

private theorem add_rows {L : List V} (P : Int → Int → Int) (H : V → Int)
    (M : Frame) (v : V) (a b : Int)
    (pointwise : ∀ w ∈ L,
      a*(P (dot M.1 w) (sq M.1*sq v) + P (dot M.2.1 w) (sq M.2.1*sq v)
        + P (dot M.2.2 w) (sq M.2.2*sq v)) = b*H (applyFrame M w)) :
    a*(((L.map fun w => P (dot M.1 w) (sq M.1*sq v)).sum) +
       ((L.map fun w => P (dot M.2.1 w) (sq M.2.1*sq v)).sum) +
       ((L.map fun w => P (dot M.2.2 w) (sq M.2.2*sq v)).sum)) =
    b*(L.map fun w => H (applyFrame M w)).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have h := pointwise u (by simp)
    have t := ih (by intro w hw; exact pointwise w (by simp [hw]))
    simp only [List.map_cons,List.sum_cons]
    grind

/-- After averaging the signed permutations of a seed, all seed dependence
factors into one harmonic value. No prime or spectral estimate is assumed. -/
theorem frameFour (M : Frame) (v : V) (s : Int)
    (r1 : sq M.1=s) (r2 : sq M.2.1=s) (r3 : sq M.2.2=s)
    (orth : ∀ w, sq (applyFrame M w)=s*sq w) :
    ((orbit v).map (fun w => fourth (applyFrame M w))).sum =
    -8*fourth v*(fourth M.1+fourth M.2.1+fourth M.2.2) := by
  have h := add_rows (L := orbit v) z4 fourth M v 1 (-14) (by
    intro w hw
    have he := orth w
    rw [orbitSq hw] at he
    rw [r1,r2,r3,←he]
    exact (Int.one_mul _).trans (zonalFour (applyFrame M w)))
  simp only [orbitSum,degreeFour] at h
  grind

theorem frameSix (M : Frame) (v : V) (s : Int)
    (r1 : sq M.1=s) (r2 : sq M.2.1=s) (r3 : sq M.2.2=s)
    (orth : ∀ w, sq (applyFrame M w)=s*sq w) :
    5*((orbit v).map (fun w => sixth (applyFrame M w))).sum =
    4*sixth v*(sixth M.1+sixth M.2.1+sixth M.2.2) := by
  have h := add_rows (L := orbit v) z6 sixth M v 5 3 (by
    intro w hw
    have he := orth w
    rw [orbitSq hw] at he
    rw [r1,r2,r3,←he]
    exact zonalSix (applyFrame M w))
  simp only [orbitSum] at h
  have h1 := degreeSix M.1 v
  have h2 := degreeSix M.2.1 v
  have h3 := degreeSix M.2.2 v
  grind

#print axioms frameFour
#print axioms frameSix
end A395008CubicProjection
