import OMAStatements.S_oeis_a326169

noncomputable section

-- Audited module AntCore
/-!
The finite prefix checks the original transition up to iteration 224.
An eight-phase protected core supplies a mating event every iteration thereafter.
-/

namespace A326169Proof

open OMA.S_oeis_a326169

theorem filter_contains {xs : List Cell} {f : Cell → Bool} {p : Cell} :
    (xs.filter f).contains p = (xs.contains p && f p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filter, Bool.and_eq_true]

theorem occupied_flip (s : Colony) (p : Cell) (h : p ∈ s.ants.map Ant.cell) :
    (flipOccupied s.black s.ants).contains p = !s.black.contains p := by
  have hp := List.contains_iff_mem.mpr h
  unfold flipOccupied
  simp only [List.contains_append, filter_contains, Std.TreeSet.contains_toList,
    Std.TreeSet.contains_ofList, hp, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_or]

instance : DecidablePred matesAt := fun _ => inferInstanceAs (Decidable (_ = true))

/-- Accumulate the prefix statistic while executing each transition once. -/
def auditNext (cutoff t : Nat) (value : Colony × Nat × Bool) : Colony × Nat × Bool :=
  let (s, hits, allMating) := value
  let mate := hasMating s
  (step s, hits + (if t < cutoff && mate then 1 else 0),
    allMating && (t < cutoff || mate))

def auditWith (cutoff : Nat) : Nat → Colony × Nat × Bool
  | 0 => (initial, 0, true)
  | t + 1 => auditNext cutoff t (auditWith cutoff t)

def audit (t : Nat) : Colony × Nat × Bool := auditWith 156 t

theorem auditWith_state (cutoff t : Nat) : (auditWith cutoff t).1 = colony t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (auditWith cutoff t).1 = step (colony t)
    rw [ih]

theorem audit_state (t : Nat) : (audit t).1 = colony t := auditWith_state 156 t

theorem auditWith_count (cutoff t : Nat) :
    (auditWith cutoff t).2.1 = Nat.count matesAt (min t cutoff) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs : (auditWith cutoff (t + 1)).2.1 =
        (auditWith cutoff t).2.1 + (if t < cutoff && hasMating (auditWith cutoff t).1 then 1 else 0) := rfl
    rw [hs, auditWith_state cutoff t, ih]
    by_cases ht : t < cutoff
    · rw [Nat.min_eq_left (Nat.le_of_lt ht), Nat.min_eq_left (Nat.succ_le_of_lt ht),
        Nat.count_succ, decide_eq_true ht, Bool.true_and]
      rfl
    · have ht' : cutoff ≤ t := Nat.le_of_not_gt ht
      rw [Nat.min_eq_right ht', Nat.min_eq_right (Nat.le_trans ht' (Nat.le_succ t)),
        decide_eq_false ht, Bool.false_and]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]

theorem audit_count (t : Nat) :
    (audit t).2.1 = Nat.count matesAt (min t 156) := auditWith_count 156 t

theorem audit_mating (t : Nat) (h : (audit t).2.2 = true) :
    ∀ u, 156 ≤ u → u < t → matesAt u := by
  induction t with
  | zero => intro u hu hv; omega
  | succ t ih =>
    change ((audit t).2.2 && (t < 156 || hasMating (audit t).1)) = true at h
    rw [audit_state] at h
    simp only [Bool.and_eq_true] at h
    intro u hu hv
    by_cases ht : u < t
    · exact ih h.1 u hu ht
    · have he : u = t := by omega
      subst u
      have hh : ¬ t < 156 := by omega
      simpa [hh, matesAt] using h.2

def auditBlock (start : Nat) : Nat → (Colony × Nat × Bool) → Colony × Nat × Bool
  | 0, s => s
  | d + 1, s => auditNext 156 (start + d) (auditBlock start d s)

theorem block_eq (start d : Nat) : auditBlock start d (audit start) = audit (start + d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change auditNext 156 (start + d) (auditBlock start d (audit start)) = audit (start + d + 1)
    rw [ih]
    rfl


end A326169Proof

-- Audited module AntThrough156
namespace A326169Proof

open OMA.S_oeis_a326169

def unpackCell (code : Nat) : Cell :=
  ((code % 128 : Int) - 64, (code / 128 % 128 : Int) - 64)

def packedColony (ants board eggs : List Nat) : Colony :=
  ⟨ants.map (fun a => ⟨unpackCell a, Fin.ofNat 4 (a / 16384), a / 65536 % 2 == 1⟩),
    board.map unpackCell, eggs.map (fun e => (unpackCell e, e / 16384))⟩


def fromWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => v % 16777216 :: fromWords n (v / 16777216)

def checkpoint4 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a042012040) (fromWords 5 0x20c2001fc00020c1001fc1002042) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check4 : auditBlock 0 4 (initial, 0, true) = checkpoint4 := by decide +kernel
theorem audit_at4 : audit 4 = checkpoint4 := by
  calc
    audit 4 = auditBlock 0 4 (audit 0) := (block_eq 0 4).symm
    _ = checkpoint4 := check4

def checkpoint8 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc0002042012040) (fromWords 7 0x1fc2001fc0001fc3001fc10020430020c20020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check8 : auditBlock 4 4 checkpoint4 = checkpoint8 := by decide +kernel
theorem audit_at8 : audit 8 = checkpoint8 := by
  calc
    audit 8 = auditBlock 4 4 (audit 4) := (block_eq 4 4).symm
    _ = auditBlock 4 4 checkpoint4 := congrArg (auditBlock 4 4) audit_at4
    _ = checkpoint8 := check8

def checkpoint12 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a044012040) (fromWords 9 0x20c4001fc00020c3001fc1002042001fc2001fc30020c20020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check12 : auditBlock 8 4 checkpoint8 = checkpoint12 := by decide +kernel
theorem audit_at12 : audit 12 = checkpoint12 := by
  calc
    audit 12 = auditBlock 8 4 (audit 8) := (block_eq 8 4).symm
    _ = auditBlock 8 4 checkpoint8 := congrArg (auditBlock 8 4) audit_at8
    _ = checkpoint12 := check12

def checkpoint16 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a042012040) (fromWords 9 0x1fc0001fc10020430020440020c4002042001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check16 : auditBlock 12 4 checkpoint12 = checkpoint16 := by decide +kernel
theorem audit_at16 : audit 16 = checkpoint16 := by
  calc
    audit 16 = auditBlock 12 4 (audit 12) := (block_eq 12 4).symm
    _ = auditBlock 12 4 checkpoint12 := congrArg (auditBlock 12 4) audit_at12
    _ = checkpoint16 := check16

def checkpoint20 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc0002144012040) (fromWords 7 0x1fc00020c3001fc1002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check20 : auditBlock 16 4 checkpoint16 = checkpoint20 := by decide +kernel
theorem audit_at20 : audit 20 = checkpoint20 := by
  calc
    audit 20 = auditBlock 16 4 (audit 16) := (block_eq 16 4).symm
    _ = auditBlock 16 4 checkpoint16 := congrArg (auditBlock 16 4) audit_at16
    _ = checkpoint20 := check20

def checkpoint24 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc0002144012040) (fromWords 11 0x20c4001fc00020c5001fc10021450021440020c3002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check24 : auditBlock 20 4 checkpoint20 = checkpoint24 := by decide +kernel
theorem audit_at24 : audit 24 = checkpoint24 := by
  calc
    audit 24 = auditBlock 20 4 (audit 20) := (block_eq 20 4).symm
    _ = auditBlock 20 4 checkpoint20 := congrArg (auditBlock 20 4) audit_at20
    _ = checkpoint24 := check24

def checkpoint28 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a144012040) (fromWords 13 0x21c4001fc00021c3001fc10021430020c40020c50021450020c3002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check28 : auditBlock 24 4 checkpoint24 = checkpoint28 := by decide +kernel
theorem audit_at28 : audit 28 = checkpoint28 := by
  calc
    audit 28 = auditBlock 24 4 (audit 24) := (block_eq 24 4).symm
    _ = auditBlock 24 4 checkpoint24 := congrArg (auditBlock 24 4) audit_at24
    _ = checkpoint28 := check28

def checkpoint32 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc0002144012040) (fromWords 11 0x1fc0001fc10021440021c40021c30020c5002145002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check32 : auditBlock 28 4 checkpoint28 = checkpoint32 := by decide +kernel
theorem audit_at32 : audit 32 = checkpoint32 := by
  calc
    audit 32 = auditBlock 28 4 (audit 28) := (block_eq 28 4).symm
    _ = auditBlock 28 4 checkpoint28 := congrArg (auditBlock 28 4) audit_at28
    _ = checkpoint32 := check32

def checkpoint36 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc0002242012040) (fromWords 11 0x21c2001fc0001fc10021430021c40020c5002145002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check36 : auditBlock 32 4 checkpoint32 = checkpoint36 := by decide +kernel
theorem audit_at36 : audit 36 = checkpoint36 := by
  calc
    audit 36 = auditBlock 32 4 (audit 32) := (block_eq 32 4).symm
    _ = auditBlock 32 4 checkpoint32 := congrArg (auditBlock 32 4) audit_at32
    _ = checkpoint36 := check36

def checkpoint40 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a142012040) (fromWords 13 0x1fc00021c3001fc10022430022420021430021c40020c5002145002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check40 : auditBlock 36 4 checkpoint36 = checkpoint40 := by decide +kernel
theorem audit_at40 : audit 40 = checkpoint40 := by
  calc
    audit 40 = auditBlock 36 4 (audit 36) := (block_eq 36 4).symm
    _ = auditBlock 36 4 checkpoint36 := congrArg (auditBlock 36 4) audit_at36
    _ = checkpoint40 := check40

def checkpoint44 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a142012040) (fromWords 17 0x21c2001fc00021c1001fc10021410021420021c30022430022420021430021c40020c5002145002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check44 : auditBlock 40 4 checkpoint40 = checkpoint44 := by decide +kernel
theorem audit_at44 : audit 44 = checkpoint44 := by
  calc
    audit 44 = auditBlock 40 4 (audit 40) := (block_eq 40 4).symm
    _ = auditBlock 40 4 checkpoint40 := congrArg (auditBlock 40 4) audit_at40
    _ = checkpoint44 := check44

def checkpoint48 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a142012040) (fromWords 13 0x1fc0001fc10021c10021410022430022420021c40020c5002145002044001fc2001fc30020c1) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check48 : auditBlock 44 4 checkpoint44 = checkpoint48 := by decide +kernel
theorem audit_at48 : audit 48 = checkpoint48 := by
  calc
    audit 48 = auditBlock 44 4 (audit 44) := (block_eq 44 4).symm
    _ = auditBlock 44 4 checkpoint44 := congrArg (auditBlock 44 4) audit_at44
    _ = checkpoint48 := check48

def checkpoint52 : Colony × Nat × Bool := (packedColony (fromWords 3 0x9fc000a042012040) (fromWords 13 0x20c2001fc0001fc10021420021c10022430022420021c40020c5002145002044001fc2001fc3) (fromWords 0 0x0), 1, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check52 : auditBlock 48 4 checkpoint48 = checkpoint52 := by decide +kernel
theorem audit_at52 : audit 52 = checkpoint52 := by
  calc
    audit 52 = auditBlock 48 4 (audit 48) := (block_eq 48 4).symm
    _ = auditBlock 48 4 checkpoint48 := congrArg (auditBlock 48 4) audit_at48
    _ = checkpoint52 := check52

def checkpoint56 : Colony × Nat × Bool := (packedColony (fromWords 4 0x16042009fc0002142012040) (fromWords 15 0x2041001fc00020c1001fc10020420021420021c10022430022420021c40020c5002145002044001fc2001fc3) (fromWords 0 0x0), 2, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check56 : auditBlock 52 4 checkpoint52 = checkpoint56 := by decide +kernel
theorem audit_at56 : audit 56 = checkpoint56 := by
  calc
    audit 56 = auditBlock 52 4 (audit 52) := (block_eq 52 4).symm
    _ = auditBlock 52 4 checkpoint52 := congrArg (auditBlock 52 4) audit_at52
    _ = checkpoint56 := check56

def checkpoint60 : Colony × Nat × Bool := (packedColony (fromWords 4 0x1e042009fc2002240012140) (fromWords 17 0x20430020420021c00020c00020c30020410020c20021410020400022430022420021c40020c5002145002044001fc2001fc3) (fromWords 0 0x0), 2, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check60 : auditBlock 56 4 checkpoint56 = checkpoint60 := by decide +kernel
theorem audit_at60 : audit 60 = checkpoint60 := by
  calc
    audit 60 = auditBlock 56 4 (audit 56) := (block_eq 56 4).symm
    _ = auditBlock 56 4 checkpoint56 := congrArg (auditBlock 56 4) audit_at56
    _ = checkpoint60 := check60

def checkpoint64 : Colony × Nat × Bool := (packedColony (fromWords 5 0xe1c001e0400020c200a14001a142) (fromWords 17 0x21c2002042001fc1001fc20022410022400021400020c00020c30020c20020400022430022420021c40020c5002145002044) (fromWords 0 0x0), 3, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check64 : auditBlock 60 4 checkpoint60 = checkpoint64 := by decide +kernel
theorem audit_at64 : audit 64 = checkpoint64 := by
  calc
    audit 64 = auditBlock 60 4 (audit 60) := (block_eq 60 4).symm
    _ = auditBlock 60 4 checkpoint60 := congrArg (auditBlock 60 4) audit_at60
    _ = checkpoint64 := check64

def checkpoint68 : Colony × Nat × Bool := (packedColony (fromWords 6 0x161420062c00160400021c000a042012242) (fromWords 23 0x20c20021410021400022bf00203f0021c100223f001fbf001fc00021420021c0002042001fc1001fc20022410020c00020c30022430022420021c40020c5002145002044) (fromWords 0 0x0), 4, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check68 : auditBlock 64 4 checkpoint64 = checkpoint68 := by decide +kernel
theorem audit_at68 : audit 68 = checkpoint68 := by
  calc
    audit 68 = auditBlock 64 4 (audit 64) := (block_eq 64 4).symm
    _ = auditBlock 64 4 checkpoint64 := congrArg (auditBlock 64 4) audit_at64
    _ = checkpoint68 := check68

def checkpoint72 : Colony × Nat × Bool := (packedColony (fromWords 6 0x1e1420061c00160420022be009f42012242) (fromWords 22 0x214300204100223e0021c3001fc30020430022400022c00020400020c20021410021400022bf00203f001fbf0020c00020c30022430021c40020c5002145002044) (fromWords 0 0x0), 4, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check72 : auditBlock 68 4 checkpoint68 = checkpoint72 := by decide +kernel
theorem audit_at72 : audit 72 = checkpoint72 := by
  calc
    audit 72 = auditBlock 68 4 (audit 68) := (block_eq 68 4).symm
    _ = auditBlock 68 4 checkpoint68 := congrArg (auditBlock 68 4) audit_at68
    _ = checkpoint72 := check72

def checkpoint76 : Colony × Nat × Bool := (packedColony (fromWords 7 0xdfc00162440061c201e04000a2c000204201a244) (fromWords 30 0x22c40022430021c10023400022c300233f0021c2001f41002242002142002042001f420021c00022be00214300223e001fc30020430022400022c00020400020c200203f001fbf0020c00020c30021c40020c5002145002044) (fromWords 0 0x0), 5, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check76 : auditBlock 72 4 checkpoint72 = checkpoint76 := by decide +kernel
theorem audit_at76 : audit 76 = checkpoint76 := by
  calc
    audit 76 = auditBlock 72 4 (audit 72) := (block_eq 72 4).symm
    _ = auditBlock 72 4 checkpoint72 := congrArg (auditBlock 72 4) audit_at72
    _ = checkpoint76 := check76

def checkpoint80 : Colony × Nat × Bool := (packedColony (fromWords 7 0xe0c001614600e2c0015f4200a1c0002142012242) (fromWords 26 0x21c20021c50021c3002241001fc10020400022440022c40021c10023400022c300233f002142001f420021c00022be00214300223e001fc300204300203f001fbf0020c00020c30020c5002044) (fromWords 0 0x0), 5, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check80 : auditBlock 76 4 checkpoint76 = checkpoint80 := by decide +kernel
theorem audit_at80 : audit 80 = checkpoint80 := by
  calc
    audit 80 = auditBlock 76 4 (audit 76) := (block_eq 76 4).symm
    _ = auditBlock 76 4 checkpoint76 := congrArg (auditBlock 76 4) audit_at76
    _ = checkpoint80 := check80

def checkpoint84 : Colony × Nat × Bool := (packedColony (fromWords 7 0x5fc201e04400e2be01e0420022c000224201a144) (fromWords 24 0x20450021c40022400022bf0021c10020410020c6002243001fc20021410021460022420022c00021c50022440022c40022c30022be00214300223e00203f001fbf0020c3002044) (fromWords 0 0x0), 5, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check84 : auditBlock 80 4 checkpoint80 = checkpoint84 := by decide +kernel
theorem audit_at84 : audit 84 = checkpoint84 := by
  calc
    audit 84 = auditBlock 80 4 (audit 80) := (block_eq 80 4).symm
    _ = auditBlock 80 4 checkpoint80 := congrArg (auditBlock 80 4) audit_at80
    _ = checkpoint84 := check84

def checkpoint88 : Colony × Nat × Bool := (packedColony (fromWords 7 0xdfc001604400e1be0161440022be00a24201a044) (fromWords 28 0x20c40021430020430022c2001fc10021bf00223e001fc30022c100223f001fc40020c20022410021440020450021c40022400021c10020c60022430021410021460021c50022440022c40022c300203f001fbf) (fromWords 0 0x0), 5, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check88 : auditBlock 84 4 checkpoint84 = checkpoint88 := by decide +kernel
theorem audit_at88 : audit 88 = checkpoint88 := by
  calc
    audit 88 = auditBlock 84 4 (audit 84) := (block_eq 84 4).symm
    _ = auditBlock 84 4 checkpoint84 := congrArg (auditBlock 84 4) audit_at84
    _ = checkpoint88 := check88

def checkpoint92 : Colony × Nat × Bool := (packedColony (fromWords 7 0x5fc201df440062be01e2420022c000a142019f44) (fromWords 31 0x1f45001fc40021c20022bd001fc50021c300204100223d0020400022bf002044002242001fc00022be0021be0020c40021430022c20021bf0022c10020c20020450020c60021410021460021c50022440022c40022c300203f001fbf) (fromWords 0 0x0), 5, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check92 : auditBlock 88 4 checkpoint88 = checkpoint92 := by decide +kernel
theorem audit_at92 : audit 92 = checkpoint92 := by
  calc
    audit 92 = auditBlock 88 4 (audit 88) := (block_eq 88 4).symm
    _ = auditBlock 88 4 checkpoint88 := congrArg (auditBlock 88 4) audit_at88
    _ = checkpoint92 := check92

def checkpoint96 : Colony × Nat × Bool := (packedColony (fromWords 7 0x5fc20160440062c001624400a2c2002140019f44) (fromWords 41 0x1fc4002243002043002342001fc10020c0001fc30023410020c1001f4100233f001f43001f4200233e001f44002142001fc20022c0001f450022bd001fc500204100223d002040002044001fc00021be0020c40021430022c20021bf0020c20020450020c60021460021c50022440022c40022c300203f001fbf) (fromWords 0 0x0), 5, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check96 : auditBlock 92 4 checkpoint92 = checkpoint96 := by decide +kernel
theorem audit_at96 : audit 96 = checkpoint96 := by
  calc
    audit 96 = auditBlock 92 4 (audit 92) := (block_eq 92 4).symm
    _ = auditBlock 92 4 checkpoint92 := congrArg (auditBlock 92 4) audit_at92
    _ = checkpoint96 := check96

def checkpoint100 : Colony × Nat × Bool := (packedColony (fromWords 7 0xe0c201e1420063c201e34200a2c4002142019f44) (fromWords 31 0x23440023c10022c3002042002141002340002140002243002342001fc10020c0001fc3001f4100233f001f43001f4200233e0021420022bd00204100223d002040001fc00021be0021bf0020450020c60021460021c500203f001fbf) (fromWords 1 0x6142), 5, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check100 : auditBlock 96 4 checkpoint96 = checkpoint100 := by decide +kernel
theorem audit_at100 : audit 100 = checkpoint100 := by
  calc
    audit 100 = auditBlock 96 4 (audit 96) := (block_eq 96 4).symm
    _ = auditBlock 96 4 checkpoint96 := congrArg (auditBlock 96 4) audit_at96
    _ = checkpoint100 := check100

def checkpoint104 : Colony × Nat × Bool := (packedColony (fromWords 8 0x21c10060c401e04200e3c001e34000a1c400a040011f42) (fromWords 36 0x2244002043001ec2002141002143001ec30022c10020c10023420022c20022c4001f440023c2002344002042002340002140001fc1001fc3001f4100233f001f4200233e0022bd00204100223d002040001fc00021be0021bf0020450020c60021460021c500203f001fbf) (fromWords 0 0x0), 6, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check104 : auditBlock 100 4 checkpoint100 = checkpoint104 := by decide +kernel
theorem audit_at104 : audit 104 = checkpoint104 := by
  calc
    audit 104 = auditBlock 100 4 (audit 100) := (block_eq 100 4).symm
    _ = auditBlock 100 4 checkpoint100 := congrArg (auditBlock 100 4) audit_at100
    _ = checkpoint104 := check104

def checkpoint108 : Colony × Nat × Bool := (packedColony (fromWords 8 0xa0c1005fc401df4000e3c001e33e0022c4002140011f40) (fromWords 42 0x23c1001f410020c0001ec0002243002142002441001ec10022bf0020440021c30021c2001fc20024400022c00021c40020c40021c10023c0001ec2002143001ec30022c10023420022c20022c4001f440023c200234400214000233e0022bd00223d001fc00021be0021bf0020450020c60021460021c500203f001fbf) (fromWords 0 0x0), 6, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check108 : auditBlock 104 4 checkpoint104 = checkpoint108 := by decide +kernel
theorem audit_at108 : audit 108 = checkpoint108 := by
  calc
    audit 108 = auditBlock 104 4 (audit 104) := (block_eq 104 4).symm
    _ = auditBlock 104 4 checkpoint104 := congrArg (auditBlock 104 4) audit_at104
    _ = checkpoint108 := check108

def checkpoint112 : Colony × Nat × Bool := (packedColony (fromWords 8 0x9fbf00dec401df3e0063c001623e0023c400a13e012042) (fromWords 41 0x1ec50023bf001f3f001f45002343001fc100204000233f0022c300234000213f0022be001fc40020c1001f400023c1001ec0002243002142002441001ec10022bf0020440021c30021c20024400022c00021c40020c40021c1001ec2002143001ec30022c10023420022c20023c20020450020c60021460021c5) (fromWords 0 0x0), 6, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check112 : auditBlock 108 4 checkpoint108 = checkpoint112 := by decide +kernel
theorem audit_at112 : audit 112 = checkpoint112 := by
  calc
    audit 112 = auditBlock 108 4 (audit 108) := (block_eq 108 4).symm
    _ = auditBlock 108 4 checkpoint108 := congrArg (auditBlock 108 4) audit_at108
    _ = checkpoint112 := check112

def checkpoint116 : Colony × Nat × Bool := (packedColony (fromWords 11 0x203f00e1bc00203d009fbf005fc60160400062c201623e0023c400223e012042) (fromWords 59 0x1fc5002344001fc200203f00223d001fbd002345001fc300234100203e0023c5001f4400204300213d0023c4001ec40020420023c000223e00213e001f3e001ec50023bf001f3f002343001fc100204000233f0022c300213f0022be001fc40020c1001f400023c1001ec0002243002142002441001ec10022bf0020440021c30021c20024400022c00021c40020c40021c1001ec2002143001ec30023420022c20023c20020450020c60021460021c5) (fromWords 1 0x623e), 9, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check116 : auditBlock 112 4 checkpoint112 = checkpoint116 := by decide +kernel
theorem audit_at116 : audit 116 = checkpoint116 := by
  calc
    audit 116 = auditBlock 112 4 (audit 112) := (block_eq 112 4).symm
    _ = auditBlock 112 4 checkpoint112 := congrArg (auditBlock 112 4) audit_at112
    _ = checkpoint116 := check116

def checkpoint120 : Colony × Nat × Bool := (packedColony (fromWords 12 0x1e1be00203f0061be00a03f009fbf00dfc401614200e2c001633e00a3c400a13c01a040) (fromWords 67 0x24440022c10021410021bf0020bf00203f00233d001f4500244300223f0020be00203e0022bd00223d001f460023c300204100223e00223c001fc600203d002344001fc2001fbd002345001fc30023c5001f4400204300213d001ec40023c000213e001f3e001ec50023bf001f3f002343001fc100233f0022c300213f001fc4001f400023c1001ec0002243002142002441001ec10022bf0020440021c30021c20024400022c00021c40020c40021c1001ec2002143001ec30023c20020450020c60021460021c5) (fromWords 1 0x61be), 10, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check120 : auditBlock 116 4 checkpoint116 = checkpoint120 := by decide +kernel
theorem audit_at120 : audit 120 = checkpoint120 := by
  calc
    audit 120 = auditBlock 116 4 (audit 116) := (block_eq 116 4).symm
    _ = auditBlock 116 4 checkpoint116 := congrArg (auditBlock 116 4) audit_at116
    _ = checkpoint120 := check120

def checkpoint124 : Colony × Nat × Bool := (packedColony (fromWords 14 0x223d00623e0161be00203f00e1be00a0410020bf005fc60161420061c001e23c0023c400a13c01a03e) (fromWords 58 0x1fc50020c100223d0021bc0020c000203e0021bb0022400022be00213b0023c400233e00213c0024440022c100233d002443001f4600204100223c001fc600203d001fc2001fbd002345001fc30023c500204300213d001ec40023c0001f3e001ec50023bf001f3f001fc100233f0022c3001f400023c1001ec0002243002441001ec10022bf0020440021c30024400021c40020c4001ec2002143001ec30023c20020450020c60021460021c5) (fromWords 1 0x61be), 12, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check124 : auditBlock 120 4 checkpoint120 = checkpoint124 := by decide +kernel
theorem audit_at124 : audit 124 = checkpoint124 := by
  calc
    audit 124 = auditBlock 120 4 (audit 120) := (block_eq 120 4).symm
    _ = auditBlock 120 4 checkpoint120 := congrArg (auditBlock 120 4) audit_at120
    _ = checkpoint124 := check124

def checkpoint128 : Colony × Nat × Bool := (packedColony (fromWords 17 0x121bf0121bd01223f00a23d00614001e1bc00203f0062be00204300a0bf00dfc601e04000e1be01613e0024c200223e01213e) (fromWords 63 0x1fc7002442002041001fbf0020be0022bd002047001fc000223d0022bc0020460023c30020c200204200204000213e00223c0021420021c0001fc50021bb0022400022be00213b00233e0024440022c100233d001f4600203d001fbd0023450023c5002043001ec40023c0001f3e001ec50023bf001f3f001fc100233f0022c3001f400023c1001ec0002243002441001ec10022bf0020440021c30024400021c40020c4001ec2002143001ec30023c20020450020c60021460021c5) (fromWords 0 0x0), 15, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check128 : auditBlock 124 4 checkpoint124 = checkpoint128 := by decide +kernel
theorem audit_at128 : audit 128 = checkpoint128 := by
  calc
    audit 128 = auditBlock 124 4 (audit 124) := (block_eq 124 4).symm
    _ = auditBlock 124 4 checkpoint124 := congrArg (auditBlock 124 4) audit_at124
    _ = checkpoint128 := check128

def checkpoint132 : Colony × Nat × Bool := (packedColony (fromWords 17 0x1a1c101a1bf01234100a23f0060400162bc009f3f0062be002041009fbd005fc601e04000e2bc01613e00a3c200a23e01a13c) (fromWords 60 0x2241001fc10022bf00223f0022bb002443001fc20022c0002240001fc000223e00203e00223d00223b0024c30020c0002040001fc60024c20021400021bf001fc70020470022bc0023c30020c20021420021bb00213b002444001f46001fbd0023450023c5001ec40023c0001f3e001ec50023bf001f3f00233f0022c3001f400023c1001ec0002243002441001ec10020440021c30024400021c40020c4001ec2002143001ec30023c20020c60021460021c5) (fromWords 2 0x60400062bc), 15, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check132 : auditBlock 128 4 checkpoint128 = checkpoint132 := by decide +kernel
theorem audit_at132 : audit 132 = checkpoint132 := by
  calc
    audit 132 = auditBlock 128 4 (audit 128) := (block_eq 128 4).symm
    _ = auditBlock 128 4 checkpoint128 := congrArg (auditBlock 128 4) audit_at128
    _ = checkpoint132 := check132

def checkpoint136 : Colony × Nat × Bool := (packedColony (fromWords 19 0x160c201e23c0122c101a0c101234100a23f0061400162be009f4100e1bc009f43009ebf0060c80160420061bc01613e0024c200223e01213a) (fromWords 73 0x20c7001fc30024420022c10021410020c1002041001fc100213f001f3f0021be00223d0021bd00213d0020ba0022c2002240001fc00021bf0020bf00233d0020bd0020bb0020460023420020420021c000204000223f00223e0020be001fbe00233c0022bc00223c0023410021c10022be00213e00213c0022bb00203e0024c30024c2001fc70020c2002142002444001f460023450023c5001ec40023c0001ec50023bf00233f0022c30023c1001ec0002243002441001ec10020440021c30024400021c40020c4001ec2002143001ec30020c60021460021c5) (fromWords 0 0x0), 16, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check136 : auditBlock 132 4 checkpoint132 = checkpoint136 := by decide +kernel
theorem audit_at136 : audit 136 = checkpoint136 := by
  calc
    audit 136 = auditBlock 132 4 (audit 132) := (block_eq 132 4).symm
    _ = auditBlock 132 4 checkpoint132 := congrArg (auditBlock 132 4) audit_at132
    _ = checkpoint136 := check136

def checkpoint140 : Colony × Nat × Bool := (packedColony (fromWords 20 0x21bd01e0c001e23c0123bf019fc101a33f00233f00e03e01e3be00203f00e1bc002043001fbf00e0c601e0420061be01e13c00a4c200a13e01a03c) (fromWords 77 0x20430025420020c100233f0022bf00203f001fbf0021be0021bd00213d0020bc0020470020c3002042001fc2002541001f3e0020480020c2001f420024c10020c0001f4000233e001ebe00223c00213b0020c8001f43001f41002140001ebf00213a002442001fc100213f0020ba0022c20021bf00233d0020bd0020460023420021c00020400020be001fbe00233c0022bc0021c10022bb00203e0024c3001fc7002444001f460023450023c5001ec4001ec50022c30023c1001ec0002243002441001ec10020440021c30024400021c40020c4001ec2002143001ec30020c60021460021c5) (fromWords 1 0x633f), 17, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check140 : auditBlock 136 4 checkpoint136 = checkpoint140 := by decide +kernel
theorem audit_at140 : audit 140 = checkpoint140 := by
  calc
    audit 140 = auditBlock 136 4 (audit 136) := (block_eq 136 4).symm
    _ = auditBlock 136 4 checkpoint136 := congrArg (auditBlock 136 4) audit_at136
    _ = checkpoint140 := check140

def checkpoint144 : Colony × Nat × Bool := (packedColony (fromWords 23 0x121bd01223d01e3bf00a0bd01dfc001e13c01a2c1019fc101a23f00233d00df3e0163c000213d0061be00a041009ebf0060c8015f440061c001623c0024c200a03e01213c) (fromWords 75 0x20c7002341001fc1001f3f0020be0022bd00213d0020bd00223b001fc30022c000243f00223f001fbf0022be00223d0021bc0021bb0020bb00233f00243e00223e00203e00223c00203b0024c20023be00213e00203c0025420020c3002541002048001f42001f40001ebe00213b0020c8001f41002140001ebf00213a00213f0020ba0022c200233d0023420021c000233c0022bc0021c10022bb0024c3001fc7002444001f460023450023c5001ec4001ec50022c30023c1001ec0002243001ec10020440021c30024400021c40020c4001ec2002143001ec30021460021c5) (fromWords 1 0x613d), 20, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check144 : auditBlock 140 4 checkpoint140 = checkpoint144 := by decide +kernel
theorem audit_at144 : audit 144 = checkpoint144 := by
  calc
    audit 144 = auditBlock 140 4 (audit 140) := (block_eq 140 4).symm
    _ = auditBlock 140 4 checkpoint140 := congrArg (auditBlock 140 4) audit_at140
    _ = checkpoint144 := check144

def checkpoint148 : Colony × Nat × Bool := (packedColony (fromWords 29 0x20c10021bf01624100e2bb009fbf0021bc0122bd01233d0163bf00a0bf0160c201613c0122c1019ec301223f00233b00e03e01e2be00a03b0061c000a041009ebf00e0c8015f460061c201623c0025c000204001a03c) (fromWords 65 0x20c9001f45001f430020c10025400022400022bf0021bf00213f00223d00213c0022bb0021490021c00020c000213e0020bd002148001fc20024c1002340001fbe00223c001f440022c10023c00023bf001f3e0021bd0020c7002341001fc30022be00203b00203c0025420020c3002048001ebe001f4100214000213a0020ba0022c20023420024c3001fc7002444001f460023450023c50022c30023c1002243001ec10020440021c30024400021c40020c4001ec2002143001ec30021460021c5) (fromWords 0 0x0), 23, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check148 : auditBlock 144 4 checkpoint144 = checkpoint148 := by decide +kernel
theorem audit_at148 : audit 148 = checkpoint148 := by
  calc
    audit 148 = auditBlock 144 4 (audit 144) := (block_eq 144 4).symm
    _ = auditBlock 144 4 checkpoint144 := congrArg (auditBlock 144 4) audit_at144
    _ = checkpoint148 := check148

def checkpoint152 : Colony × Nat × Bool := (packedColony (fromWords 31 0x1623f0122c10020bf0022bd01e23f0062bb009ebf0022bc01a1bf01233f0164c10021bd01e0c001e23a0123bf011ec301a23f00a23d00e13e01e1bc00203b00e1be009f3f001ebd0061c801604800e1c001e33c00a4c0002142019f3c) (fromWords 85 0x21c7002047001e430024c000233f00223f0021bf00203f001f3f00223e0022bd00223d0021bd00213d001e3d00223c001fbb0022ba002147001e440025410021410020410021c0002040001fc0001e3e001fbd0021bb00223a001fc6001ec40021420020420025c100243f00233e0021be0020be00203d00233c00203c0020c80021c20025c0001ebf00203e00233b0020c9001f45001f430021490020bd001fc20024c1001f440023c00020c7002341001fc30025420020c3002048001f4100214000213a0020ba0022c20023420024c30024440023450023c50022c30023c1002243001ec10020440021c30021c40020c4001ec20021430021460021c5) (fromWords 1 0x623d), 25, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check152 : auditBlock 148 4 checkpoint148 = checkpoint152 := by decide +kernel
theorem audit_at152 : audit 152 = checkpoint152 := by
  calc
    audit 152 = auditBlock 148 4 (audit 148) := (block_eq 148 4).symm
    _ = auditBlock 148 4 checkpoint148 := congrArg (auditBlock 148 4) audit_at148
    _ = checkpoint152 := check152

def checkpoint156 : Colony × Nat × Bool := (packedColony (fromWords 35 0xe13f00e2bd01a23d01e1bd01624101a2c10021c10022bb01e13d00e2b9001ebf0022be01a0bf01233d01e5bf0021bb0161c001623a0124c1019ec301a14100233f0062400161bc00213d0060c0001f41009dbf00e0c60160480060c201633e00a3c000214001203a) (fromWords 81 0x20c70021c10020c000223f0021bf001e3f0021be00213e00233d0022bd00223b00213b001fba0022390025400022c0001e400022bc00223c00213c0020bc00223a0021b90021480024c1001f40001ebe001f3b0021ba0021c8001ec30022c10023bf001ebd001f3c0022bb00203b0021c7001e4300203f00213d001e3d001e44002041002040001fc0001fbd001fc60020420025c100243f0020be00203d0021c200203e00233b0020c9001f45002149001fc2001fc30025420020c3001f4100213a0020ba0024c30024440023450023c50022c30023c10022430020440021c30021c40020c4001ec20021430021460021c5) (fromWords 3 0x614000613f00613d), 27, true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check156 : auditBlock 152 4 checkpoint152 = checkpoint156 := by decide +kernel
theorem audit_at156 : audit 156 = checkpoint156 := by
  calc
    audit 156 = auditBlock 152 4 (audit 152) := (block_eq 152 4).symm
    _ = auditBlock 152 4 checkpoint152 := congrArg (auditBlock 152 4) audit_at152
    _ = checkpoint156 := check156
end A326169Proof

-- Audited module AntPacked
namespace A326169Proof

open OMA.S_oeis_a326169

-- Each packed state is checked against the original transition.
end A326169Proof

-- Audited module AntBlock159
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint159 : Colony × Nat × Bool :=
  (packedColony (fromWords 42 0x214000223c01623e01613d00e2b900a0be0121be00a13e00a1be01e1bb0122bc01224001e24100e13f00633b01a03c00a2ba005e4100624001603f0163bd01a5c000623d01a0c101a23b01e53f015e4501e0bf0062c10022410121bd0060bd0021bf005ec1005e3f0021c5012047009fc301233f00634000e1c00160bc) (fromWords 97 0x1fc70021450020430022420021410026400021c00021400020c000213f00223e001e3e00223d0023bc00223c0021bc00213c0022bb0020bb00233a001fc8001ec40022c20024c000234000263f001dbe0020bd00233c0023390020480020c60020c20022410023c00022400025bf0020bf001ebf001dbf00233e0021bd0021bb00203a0022b90020c7001e3f00223b00213b001fba0022390022bc0021b9002148001ebe001f3b0021ba0021c8001ebd001f3c0021c7001e4300203f001e3d002041002040001fc0001fbd001fc60025c100243f00203d0021c200233b0020c9001f45002149001fc2001fc30025420020c300213a0020ba0024c30024440023450023c50022c30023c10022430020440021c30021c40020c4001ec20021430021c5) (fromWords 6 0x62410062400061be00613e0060bc006140), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check159 :
    auditBlock 156 3 checkpoint156 = checkpoint159 := by
  decide +kernel

theorem audit_at159 : audit 159 = checkpoint159 := by
  calc
    audit 159 = auditBlock 156 3 (audit 156) := (block_eq 156 3).symm
    _ = auditBlock 156 3 checkpoint156 := congrArg (auditBlock 156 3) audit_at156
    _ = checkpoint159 := check159

end A326169Proof

-- Audited module AntBlock162
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint162 : Colony × Nat × Bool :=
  (packedColony (fromWords 48 0x120bb00e24000e0be00a13d0021bd00a03b0061c00062bc01a23f01213c00a1ba00613e01e23e0060be00623e0121bc01623c0162c001a14000a03e00243c01e0ba00e338001e4000234101a04001a2bc01654000233e01604101e1bb01263e011e440120be00a1c000e2bf01613d00a0bc006141009dc2009e3e00e1430160c900df430162c100243f00a0bf0120bd) (fromWords 96 0x20c8002144001f44001dc4001e420020c0001dc00023bf0022bf0021bf0025be00203e00223d00213d0021bc0020bc0022bb00223a001dc5001fc40021c1001dc100234000203f00233d0022bd00223c0023bb00203b0022b9002047001e450020c1001ec10025c000233f0023bd0022ba001fc7002145002043002242002141002640001e3e00233a001fc8001ec40022c20024c000263f001dbe0020c60020c2001dbf00233e00203a0020c7001fba0021b9002148001f3b0021ba0021c8001ebd001f3c0021c7001e43001e3d002041001fc0001fbd001fc60025c100243f0021c20020c9001f45002149001fc20025420020c300213a0020ba0024c30024440023450023c50022c30023c10022430020440021c30020c4001ec2002143) (fromWords 9 0x62c000624000614000623e0060be00613d0060bd0062bc00613c), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check162 :
    auditBlock 159 3 checkpoint159 = checkpoint162 := by
  decide +kernel

theorem audit_at162 : audit 162 = checkpoint162 := by
  calc
    audit 162 = auditBlock 159 3 (audit 159) := (block_eq 159 3).symm
    _ = auditBlock 159 3 checkpoint159 := congrArg (auditBlock 159 3) audit_at159
    _ = checkpoint162 := check162

end A326169Proof

-- Audited module AntBlock165
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint165 : Colony × Nat × Bool :=
  (packedColony (fromWords 62 0x22400022bf0121be01223b00213b0020be0162c101614101604001623f0160bf0162bd0161bc0021bb01603d00233f00a0bd00e1bd00e13d00dfbb00a0c100a1bb0161bf01e0bc00e23a00a03f01a23f0020bd00223d01e13a01233b0122c10161c00060c00063be019fbb00a33900ddc00062c301dfbe01623c01a4410062be01a0400122bc0166c0015ec601e13e00614000a1c001223c00e13c00a14000dd40005dc000214401a0c80020440122c00064bf00603f01613f) (fromWords 109 0x1ec50024c1002141001dc1001d410022c00022400021400026bf0022bf0021bf0020bf00203f001fbf0024be00223e00213e0020be0021bd0020bd00203d0022bc0021bc001fbc0022bb0021bb00213b00203b0023b9001fc3002342001e41001e3f00243e0022be00243d0020bc0023b8001e44001f43001dc20023410022c1002540002040001e4000263e00243c0020bb0023380020c8002144001f44001dc4001e42001dc00023bf0025be00223d00223a001dc50023400023bb0022b9002047001ec10025c000233f0022ba001fc700214500204300224200264000233a001fc8001ec4001dbe0020c60020c20020c7001fba0021b9001f3b0021c8001ebd001f3c0021c7001e43001e3d001fc0001fbd001fc60025c10021c2001f45001fc200254200213a0024c30024440023450023c50022c30023c10022430020440021c3001ec2) (fromWords 7 0x61c000613f00613e00613d0060bd005fbb006240), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check165 :
    auditBlock 162 3 checkpoint162 = checkpoint165 := by
  decide +kernel

theorem audit_at165 : audit 165 = checkpoint165 := by
  calc
    audit 165 = auditBlock 162 3 (audit 162) := (block_eq 162 3).symm
    _ = auditBlock 162 3 checkpoint162 := congrArg (auditBlock 162 3) audit_at162
    _ = checkpoint165 := check165

end A326169Proof

-- Audited module AntBlock168
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint168 : Colony × Nat × Bool :=
  (packedColony (fromWords 70 0x20c000223f0120bd0121bc0161c101a0bf00203a01a1c10061c000e33d01e13e0162bd00e1b900613e01a2c001224201a03f01a13e01a0be0122bc01a1bb00623b01213e00e3bd00603f0021be00223e0020ba00604100613d0122be0120bb00a139005fc10161bf00e13b0061bd01213901e2bb01e33f0121bf0020bf0023bd01df3900e2b7001dc100a2c4019fbf01223b0164c100a2bf01dfc001623c01a5c1011ec501a03d00a13f0062400161be00223d0060c2001e41009dbf00e1c201e048005fc401634000a3be00a04001a03e) (fromWords 115 0x2049001e45002344002641002241001fc10024c00021c00020c000233f00223f00213f00203f00223e00233d00213d0022bc00223c0021bb00203b00223a00203a001fba001f3a0020b90022b80020c9001e460023430021430021c10021410020410024400022c0002240002140001dc000243f0022bf0022be00223d00233c0020bc00203c00213a0020ba001ec60024410026c00024bf001fbe0022bd00233b002339001ec50024c10026bf001fbf0024be001fbc0023b9002342001e4100243d0023b8001e44001f43001dc200254000263e00243c0020bb001f44001dc4001e420023bf0025be001dc50023bb0022b9002047001ec10025c00022ba001fc700214500224200233a001fc8001ec4001dbe0020c60020c20020c7001f3b0021c8001ebd001f3c0021c7001e43001e3d001fbd001fc60025c1001f45001fc20025420024c30024440023450023c50023c1002243001ec2) (fromWords 14 0x633f0061bf00613f00a0bf00a03f00a1be00a13e0060be0061bd00613d00623c00623b0061390060bd), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check168 :
    auditBlock 165 3 checkpoint165 = checkpoint168 := by
  decide +kernel

theorem audit_at168 : audit 168 = checkpoint168 := by
  calc
    audit 168 = auditBlock 165 3 (audit 165) := (block_eq 165 3).symm
    _ = auditBlock 165 3 checkpoint165 := congrArg (auditBlock 165 3) audit_at165
    _ = checkpoint168 := check168

end A326169Proof

-- Audited module AntBlock171
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint171 : Colony × Nat × Bool :=
  (packedColony (fromWords 81 0x122bd0021bd01213d00e2bf0161c00161bf00e13c0160be0123c000a1ba00a0b80060400062bf01613f01e23c01a1c001603f0060ba01e24100a1c100a23c01223d01a2be0022ba00a03f01e24001e1c001e0bf0161be01e03c01e23a01e23b00223a01e0be00a3bc00213e00624000e2bc00603a00a04200223c01e33c01613b0061b9009fc20121be00a13c0021bc0161bb01a2ba01233e01e13f00e03f00643f01203a00a2b800de4100e34201604101e1bb0125c2006241019fbf01233d016543015e45015fbd00e1bf0023410121bf00e2bb0021c3005ec100dd3d0022c3012149001fc501a23f00633e0060c0015fbe) (fromWords 111 0x20c20020420022410021c1002140002040001ec000223f0021bf0020bf00243e00233e0022be0021be00213e0020be001d3e0021bd0020bd00203d0021bc00213c00223b0021ba00213a0020b90023380021b80020c80022c30025c20021420025410020c1002041001e4000233f00223e0021bb0020ba002239001fb90023370020480022c4001fc4001dc1001dbf00213b0021b9001f390022b7002049001e450023440026410024c000203b001f3a0022b8001e46002141002440001dc000243f00233c0020bc001ec60024410026c00024bf001fbe0023390026bf0024be0023b90023420023b8001f4300254000263e001dc40023bf0025be001dc50023bb0022b9002047001ec10025c00022ba001fc7002145001fc80020c60020c7001f3b0021c8001ebd001f3c0021c7001e43001e3d001fc6001fc20024c30024440023450023c50023c1001ec2) (fromWords 21 0xa24100a2400060400061bf00613f00e0bf01203f00633e0062be0061be00a13e00a0be00633d00e23c0061bc0062ba00623a0061ba00603a0062bd0061bd), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check171 :
    auditBlock 168 3 checkpoint168 = checkpoint171 := by
  decide +kernel

theorem audit_at171 : audit 171 = checkpoint171 := by
  calc
    audit 171 = auditBlock 168 3 (audit 168) := (block_eq 168 3).symm
    _ = auditBlock 168 3 checkpoint168 := congrArg (auditBlock 168 3) audit_at168
    _ = checkpoint171 := check171

end A326169Proof

-- Audited module AntBlock174
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint174 : Colony × Nat × Bool :=
  (packedColony (fromWords 99 0x122c101233e00233d0022bb01213e00e1be00e1bd00e13d0160bd00e2b900e24001a1c201213f00a1bb0022b901223b0020b900233c01e23d00623d0160bf00a2be0121c101a1c000213d01a0bf01e44000613c00613800a03f0022be01a03e01233b01e23e019f400021b90122400061430062bc01e2bd01634000e23800e0bd01234101a1bf0120c00122bd01213b01a23b01a13a0061bc019fbd00633c0060be00224100a2bd009f39005fc40062be01a23d01223c0022b8005f4401623e00e1bc00e23a01a1bc01e33a01e2bc01a14000a04000a43e0160bc00e338001f4200a2410121400121ba01e64000234201e03d0162bf01a444011f46019ebc00a0c00062c301623f0023bc00e143009ec2009d3e00e34101e0c900604701e2bf00243f0020bf019fbf) (fromWords 106 0x20ca0020460024c4002144002242001f420022400021c00021400020c0001fc000233f00213f00203f00223e001dbe00233d0022bd00223d0022bc00223c0020bc0022bb0020bb00213a00223900213900203900223800213700214a001ec50021c40020430021c20025c1001f41001ec10023be001fbe001f3d001dbd001fba0020b7002149001fc50025430021c3002341001e410023c0001fbd001d3d0023bc00203c0020b80020c2001ec000243e001d3e0020b90023380021b80020c8002541001e400023370020480022c4001fc4001dc1001dbf001f390022b70020490023440024c0001f3a001e46002440001dc00026c00026bf0023b90023b800254000263e001dc40025be001dc50020470025c0001fc7002145001fc80020c60020c7001f3b0021c8001ebd0021c7001e43001e3d0024440023450023c5) (fromWords 22 0x634100e24000a0c000604000623f00613f01a0bf01603f0062be00623e00a0be00603e00a2bd00623d0061bd0060bd0062bc00e23c00a1bc00633b00623b00e1bb), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check174 :
    auditBlock 171 3 checkpoint171 = checkpoint174 := by
  decide +kernel

theorem audit_at174 : audit 174 = checkpoint174 := by
  calc
    audit 174 = auditBlock 171 3 (audit 171) := (block_eq 171 3).symm
    _ = auditBlock 171 3 checkpoint171 := congrArg (auditBlock 171 3) audit_at171
    _ = checkpoint174 := check174

end A326169Proof

-- Audited module AntBlock177
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint177 : Colony × Nat × Bool :=
  (packedColony (fromWords 110 0x1233e00203e0122bc00213c0161c400e13e0161be0160be0123c200223b00a2ba01e2410163c00062bd00e33901e0be00a1bf0022be00223c019fbe0023ba00223f01e24201e0bd00e13900e23901e1bb00e0370062be01a13e00a23e0120be00e33c01e14101e2400061bf01e03d01a34100a03b00a03900e0bf00634001dfbc0163bd01a13f01dfbe00623b01e1be00a0420023bb01a1bc01233f0022390021bc0162c101e13d01604001633d0161bd01e1b90161bc00a0bd01603f00233b0020bf00e2c100e33d00dfb9009fc500a1bd01e1bd01e1ba00e338001f4301a23d0022bd00a23b01e13a01243b0122bb0160c20060c00064c00121bb00a23900dec000e2bf0161c001623c01a63f0062c401a03c0122c00163c601dec601df3a00e0400022c201224000643c00a142005e4200dcbe0023420121c800a04601a2be00e3bf00e03f01df3d) (fromWords 124 0x2148001ec70020450021c3001ec30022420021420023c1002041001ec10023c00020400024bf0023bf00233f0022bf00223f0021bf0020bf001cbf0022be0021be00213e0020be00203e001f3e0021bd00213d0020bd001fbd0023bc00233c0021bc00213c00243b00233b0022bb00223b0021bb00213b00223a0021ba00213a0022b90020b9002038001f47002445002044001ec40023430020c3002341002141002440001f3f001d3f001ebb0023ba0022ba0020c9001f46001f44002143001ec2002640001f40001ebc0021380020ca0020460024c4002144001fc0001dbe00223900213900203900213700214a001ec50021c40020430025c10023be001f3d001dbd0020b7001fc5002543001d3d00203c001ec00020c8002541001e400023370020480022c4001dc1001dbf0022b70020490023440024c0001e46001dc00023b90023b800254000263e001dc40025be001dc50025c0001fc7002145001fc80021c8001ebd0021c7001e43001e3d002345) (fromWords 26 0x62420062c10062c000e24000a0c000a04000623f0061bf01e0bf02203f00e2be00a23e0061be00a13e00a0be00633d00e2bd00a23d00a1bd0060bd00633c01623c00e1bc00623b0121bb0062bc), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check177 :
    auditBlock 174 3 checkpoint174 = checkpoint177 := by
  decide +kernel

theorem audit_at177 : audit 177 = checkpoint177 := by
  calc
    audit 177 = auditBlock 174 3 (audit 174) := (block_eq 174 3).symm
    _ = auditBlock 174 3 checkpoint174 := congrArg (auditBlock 174 3) audit_at174
    _ = checkpoint177 := check177

end A326169Proof

-- Audited module AntBlock180
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint180 : Colony × Nat × Bool :=
  (packedColony (fromWords 122 0x23430022430022c100223e01203e00e33e01613c01a1c300a1bf01a14001a2bd01a1bc0162c000dfbc01633e00e0ba01a1c500a03d0122bd01a0bf01e3420061bb00623c0123400124bf00a1be0024380120bd00624100e23c0062be01df3c00633a0061bf0122410120be00213a00223a01a0bc0021360023bd01e1be0061be01e13c00a23d01214001a23f00a1c001213e01e3c100e0b9005fbb0020c000a241019fbd01a2be01e1bd019fbf00a23c01a0bd00dfc000e43b01613e0162bf0062b900e23a0122c201213c01a03f01233e0122bc01a1ba01a1bb00603f019f3e0063bb00e13d00a2c200243c0020ba00df4500613f0121bc0121b9002437005fc50161bd00e23d0062bd0121390164bb01e3390120c30020bf0025bf01623b00e2b9009dc10022be0121bf01a13b0165bf0023c301e0bc01e34001a2c5011fc5019f3b009f4100e2420162c200a33d00e1c2009d41001dbf00e3c201e146005fc80162400023be00a040019e3e) (fromWords 134 0x2147001f46002245001f45001fc40023430022430023420022c10021c1001fc1001e410022c00022400021c00020c000253f00243f00213f00203f00233e00223e001ebe0023bd00233d0022bd00223d00203d001fbd001f3d0023bc0022bc00223c00213c0020bc00213b0020bb001fbb0024ba0023ba00223a0021390020b90023b80022b80023b70020b6002047002346001fc60022440022c30021c2001dc20020c1002140001fbf001d3e00233c00203c0022bb00243a00213a0022390020390022380023c6001ec6001f430022c20020c2001e4200234000263f001cbe001fbc0023bb00203b001f3a001fb9002338002037002148001ec7002045001ec30023c1001ec10024bf001cbf001f3e0022b9002038001f47002445002044001ec40020c3001f3f001ebb0020c9001ec2002640001f40001ebc0021380020ca0024c4002144001dbe00213700214a001ec50025c10023be001dbd002543001d3d0020c8002541002337002048001dbf0022b7002049001e46001dc0001dc4001dc50025c0002145001fc8001e43001e3d) (fromWords 30 0x5fc50062c200624100a2c000a24000e0c000a0400065bf00a23f0061bf0220bf02a03f00e33e0122be00e1be00a13e00a0be00a33d0162bd01223d00a1bd00a0bd00603d0062bc01a23c00e1bc00623b0161bb0062c100a23e), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check180 :
    auditBlock 177 3 checkpoint177 = checkpoint180 := by
  decide +kernel

theorem audit_at180 : audit 180 = checkpoint180 := by
  calc
    audit 180 = auditBlock 177 3 (audit 177) := (block_eq 177 3).symm
    _ = auditBlock 177 3 checkpoint177 := congrArg (auditBlock 177 3) audit_at177
    _ = checkpoint180 := check180

end A326169Proof

-- Audited module AntBlock183
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint183 : Colony × Nat × Bool :=
  (packedColony (fromWords 138 0x122c20122400123bd01223d00e3410160be00e2bb01643c0161bb00e23b009f4400a1c000263e019fbe0122bd0022ba00e3c10061c300e33f00e2bc01dfbe00a23f01223b01624300e13d0160c201e33d01613c0123c1001fbd01a33f0021bb01e2430060bf01e33b01e03d01a24100a0ba00233d0163c001653f00e13c0063ba01613f00224200a13d00a1bd019f3d0023390021be01e2c101e13e0061ba00e1b801613e0061b800633d01a1bf0021bf01213b00e1bd0161c00162bf00624201e0be01a2c0009fba0020ba00604000e2bf01df3d01e33c0122be01604100e1bc01e13b009fbf00a43a01a03f0122c000a2b800a13b01e3400161bc01e0bf01e3bc01e23a01613a01613b00213e015fc000a3ba00223c0063440063be00e13a001f4600223e01e23c01623b0064b9001fc401a0be00a13e0023be01e0b70124bc01243a01e04100e03f00e63f01a13c00a1ba005d4100e33e01e13f0160bd01a4c000e3430120bd01233f01634501604701deb900debf00a24301a2c300e2bd00a0c1005dc1005d3f00a3c301a147009fc701234100e43c0060c0015dbe) (fromWords 128 0x21c7002046002344001f440024430023430022c3002242002042002241002540002140002040001ec0001dc00023bf0022bf00223f0021bf0020bf001fbf0025be00253e0022be0021be00213e0020be00203e001f3e0021bd00213d0020bd001fbd0021bc00243b00223b0021bb0020bb00223a0021ba00203a001eba0022b90021b90024b80020b80021b70021c6001f450023c40022c40021c40024420021420021c00024be0023be001fbe001fbc0022ba0024390021460022c50021c50023c30021c3001f41001dc1001d41001e3e001f3b00233a0020ba002437002136002147001f46002245001fc1001e4100243f001ebe0023b80022b80023b70020b6002346001dc20022380023c6001f43001e4200263f001cbe001fb9002037002148001ec7002045001ec3001ec1001cbf002038001f47002445002044001ec4001ebb0020c9001ec2001ebc0020ca0024c400214400214a0025c1002543001d3d0020c80025410023370022b7002049001e46001dc4001dc5002145001e43) (fromWords 45 0x63440063430062430062420063c10063410062c100634000e2c00061c000e0c001204000633f00a2bf00a23f00a1bf00a13f02e0bf03203f01233e01a2be01223e00e1be01a13e00a0be01233d01a2bd00e1bd00613d0060bd00643c00633c0062bc01623c01a1bc00613c00623b01e1bb00e13b00643a00623a00a13a0062c200a24001623d), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check183 :
    auditBlock 180 3 checkpoint180 = checkpoint183 := by
  decide +kernel

theorem audit_at183 : audit 183 = checkpoint183 := by
  calc
    audit 183 = auditBlock 180 3 (audit 180) := (block_eq 180 3).symm
    _ = auditBlock 180 3 checkpoint180 := congrArg (auditBlock 180 3) audit_at180
    _ = checkpoint183 := check183

end A326169Proof

-- Audited module AntBlock186
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint186 : Colony × Nat × Bool :=
  (packedColony (fromWords 157 0x22430022c00023bf0120bd0120bc01223a0121ba00e2c20163c200e24001624100e1bd01643d0162bd01613b0123c50123c400a23f0024b901e2420161c201e33d01e2bd00244001a0bf0023ba01a33d01a1bc00a13a00dfc400e1400065c0015f4001e23d00e2380024c200a1c200a33e0023bb011fbf0062c10162bb01224200a03c019fc301243c01213b016343005f3d0162bf00e23901a24400a0be01a33c01213e01e1c100613c00e3bd01a2c101a43e00223d00a2bb01a03e0062c20060bf00613f015fbd00e3b900623e0123c001a03d0022bb0022b701223f00a0b700233e01614100623f01e1bb0021bc01a1bf0123be002341019fbf016340005f3a00613a00a03f0022be019f3e01a33b01e23c019f420021bd01223c00e03f0063ba01dfbd01634200e3380060bb01243f01a1bb0120c00124bb01a13901a03901213c00e1bc019ebf00643a0062be0024430024bf00223b00dec40061c001233b01233a00a3ba00df4401e03e00e1be00e33c0121b801e43c0164bc01214000a04000a53e01e0ba00e13a001e4200a33f0122400121be01e53e00234201613d0163c101a246019f48019eba001fc00062c301e3430023bc006041001ec0009c400064450161c900e04501e2c100253b0020bf019cbd) (fromWords 148 0x21c8001fc80022c6001f45001ec50024440022c40023c30022430020430022c20021c2001fc20023c10023410022c10021410023c00023400022c00022400020c0001e40001cc00023bf00233f00213f00203f00233e00223e001fbe00243d0023bd00233d0022bd00223d00243c0023bc00233c0022bc00223c00213c001fbc0024bb00243b00233b0022bb00213b0020bb00243a00233a0022ba00213a001f3a002439002239002139002237001fc60023430021c30023c2002441001dc100263f0024bf001fbf00243e001d3e0024bd001fbd002047001fc40020c20020410024c0001ebf001d3f00263e001dbe00203d001f3d001fba0024b9001eb90021b80020b70021c7002443002540001ec0001dc000253e00203a001eba0024b80020b80021b70021c60021c40021420021460021c5001f41001e3e001f3b002437002136002245001ebe0023b80023b70020b60023460023c6001f43001e42001cbe002037001ec7002045001ec3001ec1002038001f47002445002044001ec4001ebb0020c9001ec2001ebc0020ca0024c400214400214a0025c10025430020c80025410023370022b7002049001e46001dc4001dc5002145001e43) (fromWords 48 0x634200a2c200a2420061c200634100a2c10063c000634000e2400061c00061400120c001604000633f00a2bf00e23f00e1bf00a13f0360bf03603f00653e0063be01633e01e2be01623e0121be02213e00e0be0063bd01233d01e2bd01e23d00e1bd00a13d00a33c01623c01e1bc01213c0064bb0062bb00a23b0221bb00e13b0060bb00613a0062c00060bd00623a), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check186 :
    auditBlock 183 3 checkpoint183 = checkpoint186 := by
  decide +kernel

theorem audit_at186 : audit 186 = checkpoint186 := by
  calc
    audit 186 = auditBlock 183 3 (audit 183) := (block_eq 183 3).symm
    _ = auditBlock 183 3 checkpoint183 := congrArg (auditBlock 183 3) audit_at183
    _ = checkpoint186 := check186

end A326169Proof

-- Audited module AntBlock189
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint189 : Colony × Nat × Bool :=
  (packedColony (fromWords 184 0x2443011ec10123c00124bc01213a00e44101644200e33f01614100e13e00e4bd00e33c00e3bb00e4b900e33901a1430123420125bf0021bd01a33e00a0bc01a0bd01253c01a23c01213c0123410022b90061c300e23e00633f01613f01613e01e2ba01623c0022c301a3c300a1410122420022be01a43c0123be01223a0164470164460062bf00e43701a2430122c101233c01a1bc0064c201e03d00643c01e2bd01613c0060bc001fc500223f0025c1019e3f01a13e00a23900e44200e24200e2be00633d015f3f00a2c20123bc01e1c200e0ba015f4301e3ba0161bb012442009f3e0122c00022380162c400603e0162be01e0be01a1c000223b00a2bc01e2410164c00062bd00e33b0160be00a2c10020be00223e019fbe0024b800a23d0164400160bf00e23900633701e1bf00613900e3bc01224000a1400122ba00e23c01e13d01634000e3bf01604101a34100203900a13900e0bf00e33e01dfbc01e2bb01a13d015ec200e23d01e1ba00203e00a2b9011fbc01a24100a3370021bc01e4bf01613b01604001653b01e0b901dfb70161bc0022bd015e4100253b00a1bd00e4c100e53d00e1bb009dc30021c101e3b90163ba00633a00204501213d00a1bf00233d01e13601243b0124bb0160c20060c000e4be0121bb00213b00dec00062c101e1be01624001253d00e2c201a03e0124c00161c6015ec801df3a00df400022c201234400633c002142005f40005cc000a4460121c8009f4401a1c20064bd00e03f015d3d) (fromWords 146 0x21480024c60024460024450024430022c30021c30023c20023420022420024c10024410023c10022410021c1001f410024400021c00021400020400024bf00243f0022bf00223f0021bf0020bf001f3f001cbf0023be0022be0021be00213e0020be00203e001fbe0024bd0021bd00213d0020bd0022bc0021bc001f3c001d3c00243b0023bb00223b0021bb00253a00223a0021ba0020ba0023b90022b9002239001fb90024380021b8002138001fb80021370023360021490024c5001e440024c3002343001fc1001e41001ec00023bf001fbf001c3f001f3d00253c00243c001cbc00203b0022b80022b60021c9001f480022460023c4002244001fc30025c0001f40001c40001cbd00203c00253b0020390023380022380021c8001fc80022c6001ec5002444002043001cc0001fbc002237001fc6001dc100263f001d3e002047001d3f00263e001dbe001eb90021c7001dc000203a0021c60021c4002142002146001e3e002437002136001ebe0020b6002346001f43001cbe002037001ec30020440020c9001ec2001ebc0020ca0024c400214400214a0025c10025430020c8002337002049001e46001dc4001dc5002145) (fromWords 52 0x64460062c300624300644200634200a2c20162420061c200634100a2c100614100e24000a1c00120c001a0400064bf00a33f00a2bf01223f01a1bf00613f03e0bf03603f0063be01e33e0262be01623e01a1be02213e0120be00a03e00653d01633d0262bd02223d0121bd00a13d00a0bd00643c0063bc01233c0062bc01a23c0261bc00e13c00653b00643b00a23b02a1bb01613b00623a0061ba), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check189 :
    auditBlock 186 3 checkpoint186 = checkpoint189 := by
  decide +kernel

theorem audit_at189 : audit 189 = checkpoint189 := by
  calc
    audit 189 = auditBlock 186 3 (audit 186) := (block_eq 186 3).symm
    _ = auditBlock 186 3 checkpoint186 := congrArg (auditBlock 186 3) audit_at186
    _ = checkpoint189 := check189

end A326169Proof

-- Audited module AntBlock192
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint192 : Colony × Nat × Bool :=
  (packedColony (fromWords 207 0x1e420122be01243d00233d0022bd00233a00e2c20164430163c20165c101634000e53d01653e00e1bc0164bd00e53a00e0ba01a3c700a1bf01a4400122400023bb0124bc00e3c101de4101e44001643e01e1ba00a34201244300244001214000a03d00a3bc00a33b00a2bc00a4ba00243a0161c301e2c001664100623d01e2bc00613c01603f01e5ba0162bc0160be01e2c100e23700a1c200233f00a23e01a03e01223f0123b901a13b00624301634300e1bf0162c200e23c0163be01e43c0162ba01244601a4450023be0024360162c301e34101e3bc01613e0024c301213e00a43b0123bc01213d009fbd00e0450061bf00e53f015dbf01e1be0061bb00a44100a1430022bf00233e01203e00624201e33c01a1c30020bb0120420124bb01a1bc0163c400debc01634200e1b601a1c500213f0123bd0120bd01e1400062bb00633e01a1400124bf00a1be00a33c01a0bf00e23f00e13c0061c001604000e5380061bd01a43f01a0be00a13800a3380121c000a03a0024bd0161c200e1c001633c00a23d01213c01a24100a2c0019f4201e2bf0060b900e0b70020c000243f019ebd0123ba0160bf011fc300a23c01a0bb00dfbc00633b01e03a01e1c10063b900e23a0124c001213a01a03f01a53c0121b80120b601a1bb00e23d019e4000e4b900613f00a3c000a53e00a0bc005e4300624101a2ba01a2bb00a23b00dfc501e0bb00614100e3bd01a0370164bb01653d019fc10020bf00a4bf01e23900e1bb009dbf0022c001a0bd01a13f0164bf0023c301e0be0164420122c5011ec701203b001f3f00e24201e2c400233b0060c2009f41009cc10064c801e146005fc401e2400025bc00a040011d3e) (fromWords 163 0x24c7002447002147001e470023c6001fc60022c50022450022430021c3001fc30024420023c20022c20021c2001fc2001e420023c10023410022c1002141001fc1001d410026400025c00025400024c00023400022c00022400020c000253f00243f00233f00213f00203f001ebf0025be00233e00223e001fbe00253d00233d0022bd00223d00203d001fbd001f3d001ebd0025bc00253c0024bc0023bc00233c00223c00213c0020bc00233b0022bb00213b00253a0024ba00233a0022ba0020ba0023390022b90023b80022380021380020b80021b70020b70023b6002036001e480023c7002446002345002142002042001f42001ec2001dc2001fc0001e40001d400025bd0024bd00243a001fba0023b90022390021b90020380023b7001ec8002045001fc50023440022c4001f44002143001dc30020c20025bf001f3e001d3d001f3a0024b8001fb7002148002445001f41001cbf001d3c001fb9002438001fb8002137002336002149001e440024c3001c3f001cbc0022b60021c9001f480023c4001c40001fc80022c6001ec5002444002043001dc100263f001d3e002047001d3f00263e001eb9001dc00021c4002146001ebe002346001ec30020440020c9001ebc0020ca0024c400214400214a0025430020c8002049001e46001dc4001dc5002145) (fromWords 68 0xa24300e3420122c201624200a1c200634100e2c100e2410061c100614100a44000a2c000a2400161c00061400160c001e0400064bf00643f00633f00e2bf01623f01a1bf00a13f04a0bf03e03f005dbf00653e00a3be02233e01623e0221be02613e0160be00a03e00653d0064bd0063bd02223d00e1bd00e13d0120bd00603d00653c00a43c00a3bc01633c00a2bc02223c02e1bc01613c00a33b00a2bb00e23b02e1bb01e13b0060bb00603b0064ba00623a0061ba0060ba00603a0063b90222be00643d01633d0262bd), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check192 :
    auditBlock 189 3 checkpoint189 = checkpoint192 := by
  decide +kernel

theorem audit_at192 : audit 192 = checkpoint192 := by
  calc
    audit 192 = auditBlock 189 3 (audit 189) := (block_eq 189 3).symm
    _ = auditBlock 189 3 checkpoint189 := congrArg (auditBlock 189 3) audit_at189
    _ = checkpoint192 := check192

end A326169Proof

-- Audited module AntBlock193
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint193 : Colony × Nat × Bool :=
  (packedColony (fromWords 215 0x1dbf00253e01253c00243c0020bb00203b0123b90022be00de410162bf01643e00e33c00e2bc00e33900a24201a3c301244201a5410123c000a4bd01a4be00223c01253d00a4ba00a03a0163c800e1be01e43f01e23f0063bc01e4bb00a341011ec10124c001a3be01223a00e34101644400644101614100603e0063bd00633c00e2bb0064bb00e43901224301a24001a5c10022bd01233c0021bc0120bf01263a01a23c01a03e01a2410022b70061c300e33e00623f01e03d01624001e3b801613c0022c301a2c300223f01234200a1bc01a33e0124bc01233a01e4450164460063bf00643701a24301a2c101a33c01a0be00e4c201613f00e43a01e3bb01613e005fbe009fc500a13f00a4bf019d3f01223e00a13b00e4400061440062c000e33d01603f00a1c201a2bc0161c40060bc01e0410164bc01e1bb012444009e3c01a2c200223601e1c400e13e0163be0160be0121c000233b0023be01e13f0164c000e1bd00633d01e0be0022bf00a0bc00a140019fc00025b800a13d01644001e0bd00613900e3370161c100e03900e4bc0122420022400123bc00623e01e13b01e2400062c1015f4301233f00a03900a03700e0bf00e43e015ebe0163bb01a03f01dfc200623d01e0ba00203c0023bb0120ba0122410024390022ba01e4bf01613b01604001653d0161b90160b701e1ba00a1bd015e410025390021bf00e3bf00e53d0060bd009dc300a1c10162bb0162bc00e23a009f4501213b0021c100243d01e03601a43b0125bd015fc20060c000e4be01a1b900223b00ddbe00e2bf01e0bc01614001a43f0063c401213e0124c201e2c4015ec801603c005f400022c201a24400e33a002142005f4200dcc000a44801a0c6009f4401a1c000e5bb00e03f01dd3d) (fromWords 161 0x24c8001ec70021c5001fc40024430023c30023430022c3001e430023420022420026410025c10024410022410021c1001e41001cc10024400023c00021c00021400020400024bf0022bf00223f0021bf0020bf001f3f001dbf00253e00243e0023be0022be0021be00213e0020be00203e00243d0023bd0021bd00213d0020bd00243c0022bc0021bc001fbc0024bb00243b0023bb00223b0021bb0020bb00203b0025ba0023ba00223a0021ba00213a00203a0024b90020b90025380023380021b80022370020370024360021b60020b60024c7002447002147001e470023c6001fc6002245001fc2001d410026400025c0002540001ebf0025be001fbe001f3d0023390022b90023b80022380020b80021b70023b6002036001e48002345002142001ec2001dc2001fc0001d400025bd001fba0021b90020380023b7001ec8002344001f44001dc30025bf001f3e001d3d001f3a0024b8001fb7002148001cbf001d3c001fb9002438001fb8002137002336002149001e44001c3f001cbc0022b60021c9001f48001c40001fc80022c6001ec5002444002043001dc100263f002047001d3f00263e001eb9001dc00021c4001ebe002346001ec30020440020c90020ca0024c400214400214a0025430020c8002049001e46001dc4001dc5002145) (fromWords 73 0x62c300a2430064c200e3420162c201a24200a1c20063410122c100e24100a1c1006141005e4100e44000a2c000e2400161c000a1400160c001e04000a4bf00643f00633f0122bf01a23f01a1bf00e13f04e0bf04203f0064be00643e00e3be02633e01a23e0221be02a13e0160be00e03e00a53d0064bd00643d0063bd01633d0262bd02223d00e1bd00e13d0160bd00603d0064bc00e3bc01e33c00e2bc02623c02e1bc01613c0060bc00603c0064bb0063bb00a33b00e2bb00e23b02e1bb02213b0064ba00633a00a23a0061ba0060ba00603a00643c01e2be), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check193 :
    auditBlock 192 1 checkpoint192 = checkpoint193 := by
  decide +kernel

theorem audit_at193 : audit 193 = checkpoint193 := by
  calc
    audit 193 = auditBlock 192 1 (audit 192) := (block_eq 192 1).symm
    _ = auditBlock 192 1 checkpoint192 := congrArg (auditBlock 192 1) audit_at192
    _ = checkpoint193 := check193

end A326169Proof

-- Audited module AntBlock194
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint194 : Colony × Nat × Bool :=
  (packedColony (fromWords 225 0x24c2012342011e4101214000213f00233e0121bc0124bb0123bb00233a00ddbe00e53d01653d00e43b00e0ba00e03a0163ba00e2bd009dc101233f0124be0023bc00a23c00a2b90062430163c401644301e54001e3bf00e4bc01e4bd00623d01653e00e4b900603b01a34800a13e0124bf01a1bf00a33c01a43b00e340015ec20164c10163bf01e2390023c10124c40024c101a0c10020be00243d00a2bc00233b00253b0024b901624401e23f0165c20062be01633d00e1bb01e0be01663b01e23b01603f0162420062b800a1430023be0022bf0120bd01a1c001a33801a0bc00e2c20162c400e23e01e3410061bd01e33d0164bd01633b0124c501a3c600a33f00a3b701e24201e2c001e33b0160bf00254201a0bf0024ba01a33b0121be00203e00dfc400e13e0064c0015d4001623f00e13a00a3c00021c400a2400023bd019fbf00e1c10162bd01224400a03c0120c101a43c01a13b01e44300de3b01e2c100623701a14400a0be01243e01213e01e1bf00633c00e3bd0121bf01a44000a13d00a2bd01a03e00e2be00e0bb006141015fc10065b900613e0124c001a03d00a0b90023b70122410020b900253c01e2410062410163bd00a1be0121bb0122c000a241019ec301634000e03800603800a03f00a3be011f3e01243b01e03e019f4200a1bd01213a00603d00e3ba0160bb01e24000643a0062bb01a43f01a0bb0120c001a4bd01223901a03701a13a0061be011ec100653a00e1be00243f0025bd00213d005dc40061c201a23b01233c00a1ba00df4401613c00e1c000e43c019fb601643c01e5bc01204200a04000253e0161ba00e23a001e3e00a23f01213c0121c001e43e00a34401e13d0164c3012344011f48019fbc009ec00062c301e2430023ba00e141009ec2001d4000e44701e0c5005f450161c100263b0020bf019cbd) (fromWords 171 0x24480023c80024460020c6002445001fc5001f450023c40022c40022440022430021c3001f430024c20024420022c20021c2001f420025410023410022c1002141002041001ec10024c00022c00022400020c0001f40001cc000243f0023bf00233f00213f00203f0024be00233e00223e001dbe00253d0024bd00233d0022bd00223d00203d00253c0024bc0023bc00233c00223c00213c0020bc00203c001e3c0025bb00233b0022bb00213b00263a0024ba00243a00233a0022ba0020ba0025390024390023b90021390020390025b80024370023370022b70020b70022360024c8001ec70021c5001fc4002443002343001e43002641001cc1001f3f001fbc0025ba0023ba00213a0024b90020b90025380023380021b80022370024360021b60020b60024c7002447002147001e470023c6001fc6002245001d410026400025c0002540001ebf0025be001f3d0022b90022380020b80021b70023b6001e48002345001ec2001dc2001d40001fba0020380023b70023440025bf001f3e001f3a0024b8001fb7002148001cbf001d3c001fb9002438001fb8002137002336002149001e44001c3f001cbc0022b60021c9001f48001c40001fc80022c6001ec5002043001dc100263f00204700263e001eb9001dc0002346001ec30020440020c90020ca0024c400214a0025430020c8002049001e46001dc4001dc5002145) (fromWords 80 0x63440062c300e2430162c201a24200a1c2005ec20064c10063410122c101624100e1c10061410064c000e44000634000a2c001224001a1c00160c001e040005d4000a4bf00a43f00a33f0122bf01e23f01a1bf0520bf04603f00653e0064be00643e00e3be01e2be01a23e0261be02e13e01a0be01203e00e53d0064bd00643d00a3bd01633d02a2bd02223d00e1bd01213d0160bd00a03d0064bc00a43c00e3bc02233c00e2bc02623c01613c0060bc00603c00663b00643b00e33b00e2bb00e23b0321bb02213b0060bb0064ba0063ba00a23a00a1ba00613a0060ba00603a00a34200614000a13f02233e02a1bc), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check194 :
    auditBlock 193 1 checkpoint193 = checkpoint194 := by
  decide +kernel

theorem audit_at194 : audit 194 = checkpoint194 := by
  calc
    audit 194 = auditBlock 193 1 (audit 193) := (block_eq 193 1).symm
    _ = auditBlock 193 1 checkpoint193 := congrArg (auditBlock 193 1) audit_at193
    _ = checkpoint194 := check194

end A326169Proof

-- Audited module AntBlock195
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint195 : Colony × Nat × Bool :=
  (packedColony (fromWords 240 0x11ec2012341011d4000253e0022bc01223c0120bc01203c00263b0021bb0020bb0123ba0021ba00234200214000e4c1016343015e4201614100e13e00e33d0161bd0164bc0163bc00e339009d3e00a4bd0125bd0024bb00a03a0020ba01243a00a23d005dc201e33e01e4bd00e3bb00623d0062ba0022c30124440124c301a4c001a33f00a43c01a43d0022bd01a4be00a439009fbb01e34700e13d0164c001e1be00633d01e43a0023c0011f4201a44101243f0122b90063c201e4c30064c201e0c00060bf00643e00e2bb00e33a00653c00e4b80122c40122bf01a54200a23e0123bd00223b01213e01a5bb0122bb0120bf01a1c200a23800e1420063bf0062c00160be01e1bf0163390160bd00a24201234400a1be01a2c100a13d01a2bd01253d0123bb0164c60163c70063400063b80122c201a24001a2bb01a03f00654301e0be00e4b901633c0161bf00603f009f440021be002540011dc001a1bf00a0ba00e3bf0061c50062410063be01dfbe00224101233d01e24300603d0160c201e43b01613c01a3c3001ebb01a2410022b701e14300e0bd01643f01613f01223f0023bc00243d0161c001e43f00e13c0062be01e03d00233e00213b0021c1019f4100a53900a0be01e4bf01603e0060ba00e3b601624200e0b800e53b0122c100a1c101a33d00e1bd0161bc01e2bf00e240015ec401a2c0009fb80020b800604000e3bd01df3d01643c0120be015f4300e1bc01e1390020bd00a33a01a03b01a1c00024ba00233b01644001e0ba01e0bf0164be01623a01e03601613b00a13e01dec000a4ba00223e00e43e0065be00613e001e4400224201e23a01e33b00e1b9001fc40121bc0022400024bc01dfb501a3bc01263c01604300e03f00653f01a13a0022ba005e3f00e23e01e13b0161c10124be0063450121bd01a44301e34301df47015fbd00debf00a24301a1c300e3b900a0c1005ec300dd3f00a3c7012145001fc501a14100663c0060c001dcbc) (fromWords 173 0x23480024c50020c50021c4002144001f440024c30022c30021430025c20025420023420022420020420024c10023c10022410021c10020c1001fc1001e410024400023c00023400021c0002140002040001ec00024bf0022bf00223f0021bf0020bf001fbf00253e00243e0023be0022be0021be00213e0020be00203e001e3e0025bd00243d0023bd0021bd00213d0020bd001cbd0025bc00243c0022bc0021bc00263b00253b0024bb00243b0023bb00223b0021bb0020bb00203b001e3b00253a00223a0021ba00203a0025b90022390022b8002037001fb60024480023c80024460020c6002445001fc50021c3001f43002442002541002041001f40001cc0001e3c0025bb00263a0022ba0025390024390023b90021390020390025b80024370023370022b70020b70022360024c8001ec70021c5002343001e43002641001cc1001f3f0025ba0025380021b80024360021b60020b60024c7002147001e47001fc6002245001d410026400025c0001ebf0025be001f3d0022380020b80021b70023b6001e48002345001dc2001fba0025bf001f3a0024b8001fb7002148001cbf001d3c001fb9002438001fb8002137002336002149001e44001c3f001cbc0022b60021c9001c40001fc80022c6001ec500204300263f00204700263e001eb9001dc00023460020440020c90020ca00214a0025430020c8002049001e46001dc5002145) (fromWords 74 0x63c70063440062c30122430162c201e24200a1c20064c10122c101a2410121c10061410064c000e44000634000e2c001624001a1c001a0c001e04000a4bf00a43f00a33f0122bf01e23f01a1bf00a13f0560bf04a03f0064be00643e00e3be02633e01e2be01a23e02a1be03213e01e0be01203e00e53d00a4bd00a43d00e3bd01e33d02e2bd02223d0121bd01213d01a0bd00e03d00663c00a4bc00e43c0123bc02233c02e1bc01a13c00643b0063bb01233b0122bb00e23b02613b0064ba00a23a00613a00a0ba00603a00633900a2bc02223c02e1bb0061ba006342), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check195 :
    auditBlock 194 1 checkpoint194 = checkpoint195 := by
  decide +kernel

theorem audit_at195 : audit 195 = checkpoint195 := by
  calc
    audit 195 = auditBlock 194 1 (audit 194) := (block_eq 194 1).symm
    _ = auditBlock 194 1 checkpoint194 := congrArg (auditBlock 194 1) audit_at194
    _ = checkpoint195 := check195

end A326169Proof

-- Audited module AntBlock196
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint196 : Colony × Nat × Bool :=
  (packedColony (fromWords 247 0x23440124c100214101234000263c01223b00213b015ec3016342015d4100e53d00e2bb01623d0160bd01603d00e63a00e1ba00e0ba0163bb00e1b900e34100e13f00a4410123c3019dc201a0c100a0be0023bd01223d01a43c01a33c0023b900dd3d00e4bc01e5bc00e4ba00603b0060bb01643b00e23c001e420123be01253d00a33b00a1bd00233a00e2c201644501e4c201e4bf01e33e00643d01643e0062be01e4bd00643a00dfba0123c700a0bd01a44001a13e00a2bd0124ba00e3bf015f4301e4400164400162ba00a34201a44300a44201214000213f0024be00233b0023ba00a4bc00a4380162c501e2be01654300e23d01e3bc00e23a01e13d0165bc0162bc01e0be01e1c10062390021c200a33f00a24001213e01a13f01a2b901213d0062430163450061bf01e2c000613e01e2bc01653e01e3ba01a44601a3470023c000a3380162c301e23f01e2ba01e03e0025c301a03e00253901a2bc01223f009fbf005f4500e1bd00654101ddbf0161c000e0b900243f0022450022c100243e01203e00e24001633e0122c3009fbd01a04201a3bb01a0bc01e3c2005ebc01624200e2b601a0c300a03d01a3bf01a0bf01e23e0063bd00e43c0122400124bf0021bc00233e0120bd00633f00613c00e1c001df4000653a0060bf01a43f0120be00a03a00a3360122c200a03800a4bb0162c20061c201e33c00a13d01223c01a23f0022c0019e4401e2bf005fb900e0b70020c000a33d019ebd0124bc01e0bd011fc300a13c01a0b900e0bc00e33901603c0161c10064bb00633c0124c001213a01a03f01a43e0122ba0120b601a0bb00613f019e4000e4b900623f00a3be00263e0021be00de4300e24101a1ba0123bb002239005fc501e1bb0062410064bd01203501e3bb01663d0120c30020bf00a4bf01e13900e2b9009dbf0022be0121bb0122410164bf0023c501e1bc01e44201a2c3011fc7019f3d009e3f00e2420161c400a3390060c2009e43001dbf00e3c601e14400dfc401e14000a5bc00a040019c3c) (fromWords 173 0x23c7002347001f470024c60024440023440022c4001fc4001ec40024430023c3002243001ec30024c20023c20022c20021c20021420020c2001f42001ec2001e420024410023410022c1002141001f410025400024c00022c00022400020c0001d4000253f00243f0023bf00233f00213f00203f001e3f001d3f0024be00233e00223e001fbe001d3e00253d0024bd00233d0022bd00223d00203d001fbd00263c00253c0024bc0023bc00233c00223c00213c0020bc00203c00233b0022bb00213b001fbb001ebb0024ba00243a0023ba00233a00213a0020ba0024b90023390022b90021b90023b8002036001fb50023480024c50020c50021c40021440025c20020420023c1001fc1001e41001fbf001e3e001cbd0025bc001e3b00253a0025b90022390022b8002037001fb60024480023c80024460020c6002445002442002541002041001f40001cc0001e3c00263a0020390025b80024370023370020b70022360024c8001ec7001e43002641001cc1001f3f0025ba0025380021b80024360021b60020b60024c7002147001e47001fc6002245001d410026400025c00021b7001e48001fba0025bf001f3a001fb7002148001cbf001d3c001fb9002438002137002336002149001c3f0022b60021c9001c40001fc80022c6001ec500263f00204700263e001eb90023460020440020c90020ca00214a0020c8002049001e46001dc5) (fromWords 78 0x63c70062c301224300644200a34201a2c202224200a1c20122c101e2410121c10064c000e4400122c001a24001e1c001a0c001e04000e4bf00e43f0063bf00a33f0122bf02223f01a1bf00e13f05a0bf04a03f005dbf0064be00a43e0123be02a33e0222be01a23e02a1be03613e0220be01203e01253d00e4bd00a43d00e3bd01e33d02e2bd02623d0121bd01613d01e0bd01203d0065bc00e4bc01243c0123bc02633c00a2bc02623c0321bc01a13c0060bc00643b0063bb01233b0122bb02e1bb0060bb00a4ba0063ba00a23a00a1ba00613a00a0ba00603a0063390062b90060b900a23b02213b), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check196 :
    auditBlock 195 1 checkpoint195 = checkpoint196 := by
  decide +kernel

theorem audit_at196 : audit 196 = checkpoint196 := by
  calc
    audit 196 = auditBlock 195 1 (audit 195) := (block_eq 195 1).symm
    _ = auditBlock 195 1 checkpoint195 := congrArg (auditBlock 195 1) audit_at195
    _ = checkpoint196 := check196

end A326169Proof

-- Audited module AntBlock197
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint197 : Colony × Nat × Bool :=
  (packedColony (fromWords 255 0x123c7001dbf0125bc0021bb0020bb0021ba0020b901213b00e3430164c200e14001634100e63b01623c00e13a011f4301a2c2011dc100a4bd00a23b0122bd01a03d0120bd00a5ba00223a00a03a01a33b00a13900a2c100a0bf00644201e3c201ddc101e0c000e0bd0063be01e23c01e43b01633d0063ba001dbd00a43c01a53c00a43a009fbb00a03b01a3bb00a1bc00de410163bf01e53c00633c00e1bc00e33900a2420124c501a44201253f01a2be00a3bd01a3be00a23e01a43d0024ba009f3a01e3c600e0bc01e43f01e13d0062be01e4b900a33f019ec30124c001a3c001a23a00e34101644400644301614100e13e00e4bd00e33a00e3b90064bd00643901a24501233e01a4c300a1bd01a33c0022ba0121bd01263c01a23c01213e0122410022b900e1c100634000624101613f0161400162ba01613e0022c301a2c500a13f01a24000a0be01233c01a4be01a33a0164470163480063c100e33701a2430122bf01233a0120be0065c401e03d00653a01e2bb016240005fc0009ec500223d0025c1011e3f01a14000213900e43e00e24400e2c000643f01603f00a1c00123be0162c4005fbe01604301e3ba0160bd01a342009e3c01a1c200a23601e0c200603e0163c001e0be01a1be00a33d0024bc01e23f0164c00061bd00e33d0160be0023bf0021bc002240019ec00025ba00a03f0164400160bf00e03900633701e2c100e03700e4ba01234200224201a2bc00e13c01e23b01e23e00e2bf01de4301233f00203900a03700e0bf00633e01debc01e4bb01213d015fc400613d01e0b800a03c00a2b90120bc01a14100a43b0023bc01e4bf01e13901604001e43d0162bb01e0b501e0ba0021bf01de3f00a43900a1bf00e3bd00e63d0061bf009dc30022c101e1b90163bc00e238009f4501223b00a1c100253d01603601243b01a5bd0160c40060c000e4be0121b900a23900ddbe0062bf0161bc01624201a43f0063c601223c01a3c201e2c2015fc801df3c005e400022c201224400633a002142005e44005dc000244601a0c4009f440121c00065bd00e03f01dc3b) (fromWords 164 0x1fc70023c60023c50023450022c5001fc5001f45001e440025c30025430022c30020c3001fc3001f43002342002242001dc20024c10022410021c10020c10024400023c00023400021c0002140002040001e400024bf0022bf00223f0021bf0020bf001dbf00253e00243e0023be0022be0021be00213e0020be00203e00263d00243d0023bd0021bd00213d0020bd001f3d001ebd001d3d00243c0022bc0021bc001ebc001c3c0024bb00243b0023bb00223b0021bb0020bb00203b0022ba00223a0021ba00203a0025390023b90021390020b9002338002038002035001f470024c60024440022c4001ec4002142001f42001ec2001f41002540001d4000253f001d3f001fbe001d3e00253c001fbb001ebb0023b8002036001fb50023480024c50020c50025c20023c1001fc1001e41001e3e001cbd001e3b0025b90022b8002037001fb60024480023c80020c6002041001cc0001e3c0020390025b80024370023370022360024c8001ec7002641001cc1001f3f0025ba0025380021b80024360021b60024c7002147001e47001fc60026400025c00021b7001e480025bf001f3a001fb7002148001cbf001d3c002137002149001c3f0021c9001c40001fc80022c6001ec500263f002047001eb90023460020440020c90020ca00214a0020c8002049001e46001dc5) (fromWords 81 0x63c60062440062c301224300a44200a34201e2c202624200a1c20063410162c10222410121c10064c000e4400122c001e2400221c000614001e0c001e04000e4bf01243f00a3bf00e33f0162bf02223f01a1bf01213f05e0bf04e03f00a4be00a43e0163be02e33e0262be01e23e02a1be03a13e0260be01203e0065bd01253d00e4bd00a43d00e3bd02233d02e2bd02623d0161bd01a13d0220bd01203d00e4bc01243c0163bc02a33c00a2bc02623c0361bc01a13c00a0bc00a43b0063bb01233b0122bb00e23b00a4ba00a3ba00a33a0062ba00e23a00613a00a0ba00603a0063390062b900613902a1bb0061ba01e13b), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check197 :
    auditBlock 196 1 checkpoint196 = checkpoint197 := by
  decide +kernel

theorem audit_at197 : audit 197 = checkpoint197 := by
  calc
    audit 197 = auditBlock 196 1 (audit 196) := (block_eq 196 1).symm
    _ = auditBlock 196 1 checkpoint196 := congrArg (auditBlock 196 1) audit_at196
    _ = checkpoint197 := check197

end A326169Proof

-- Audited module AntBlock198
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint198 : Colony × Nat × Bool :=
  (packedColony (fromWords 261 0x123c60024be0022bb01203a01213900213b0163c800ddbe0165bd00e1ba00e0ba00e1b900e0b801613c0023c301a44200a0c001a2c10026bb01a1bc0021ba01df4201e2c1015dc200e4bc00623c0162be01e03c01e0bc0065bb00e23900603b01e33a00613a00e2c00060c000a3c2012442011e4101214000a03d00243e0122bc01a3bb01a2bd00a33a005dbe00643d01653d00e439005fbc00603c0163bc0061bd009dc101a33f01a4bc00a2bc00a13c0023b900624301e4c401e44101e53e0162bf0063be0163bf00e23d01643e0064bb005f3b01a34600213c0124bf01a0bd00233e01253900e33e01dec20164c10163c101623b0023c10124c400a3c301a0c100a0be00253d0023ba00a33900a43d00a3b901e24401633f01e4c20061be01e33b00e2b901e1bc01663d01e23b01e13d01e2400062ba00a1410023c00022c101a0bf0121c001233a0121be00e2c20162c600e13e01e23f0060bf01633d01e4bd01e33901a3c70123c800244100a2b701e24201e2be01633b01e0bd00a5440120bd00a4ba01233b01a1c0009f40005ec600623e0065c2015e4001614100e13800a3be0022c400234000a3bf019fbf0061c101e3bd01234400203e019fc301243a01213d016343005e3d01e1c10062370121420020be01244001a03e0161bf00e33c0064bd01a1bf01a44000223d0023bd01213e0063c000e1bb00624101debf00e5b900e03e0124c001213f009fb90023b7012341009fb700253a01e34100e2410162bd0021bc01a1bb0122be00a23f011ec301634000e03800603800a03f00a2be019e3c01a43b01e13c019f440021bd01213800e03b00e2b80160bd01e14000643c0063bd01a43f01a0b90120c001a3bd01a23b01213501213a00e1be011ebf00e4380061c000a33d00a5bd00223f00ddc20062c201223901a33c0022b8005f4601e23a0061c200653e0120b601e43a01e5bc01a04400a04000253e0161ba00e238001e3e00233f01223c0122c201e43e00244601623d01e3c1012342012048011fbc001ec00062c301624500a2ba00e141001ec4009d4000644701e0c300df4301e1bf00a53d0020bf011cbb) (fromWords 173 0x24470023c70024460022450025c40022440020c4001fc4001f440024c3002443002343002243002043001ec3001e43001dc30024c20024420023c20022c20021c20020c20025c10023410022c1002141001dc10024c00022c00022400020c0001fc0001ec0001dc000243f0023bf00233f00213f00203f001e3f0024be00233e00223e001dbe0025bd00253d0024bd00233d0022bd00223d00203d001dbd00263c0025bc0024bc0023bc00233c00223c00213c0020bc00203c001f3c00263b00233b0022bb00213b001c3b00253a0024ba00243a0023ba00233a00213a0020ba0024b90024390023390022b90022390021b90022380020b80020b5001fc70023c5002345001fc50025c30025430020c3001fc3001dc20024c10020c100253e001f3d001ebd001d3d001c3c002539002338002038002035001f470024c6001ec4001f42001ec2001f41002540001d40001d3f001d3e001ebb0023b8001fb50020c50025c2001fc1001e3e001cbd001e3b0025b90022b8001fb60024480023c80020c6002041001cc00025b80024370024c8001ec7002641001cc1001f3f0025380021b80024360021b60024c7002147001e47001fc60026400025c00021b7001e480025bf001fb7002148001cbf001d3c002137002149001c3f0021c9001c400022c600263f002047001eb90023460020440020c90020ca00214a0020c8002049001e46001dc5) (fromWords 88 0x62440062c301224300a44200a3420222c202624200a1c2005dc20064410063c100634101a2c10222410161c10061410064c000e4400063400122c001e2400261c00061400220c001e04000e4bf01243f00e3bf01233f0162bf02623f01a1bf01213f0620bf04e03f00653e00e43e0163be02e33e02a2be01e23e02e1be03e13e0260be01603e00a5bd01653d0124bd00a43d0163bd02633d02e2bd02a23d0161bd01a13d0220bd01203d0124bc01243c0163bc02e33c00e2bc02a23c03a1bc02213c00a0bc00603c005fbc00a43b0063bb01233b00e23b02e1bb00a4ba00a3ba00e33a0062ba00e23a00a1ba00a13a00a0ba00a3390062b90062390061380064be00e2bb01a13b), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check198 :
    auditBlock 197 1 checkpoint197 = checkpoint198 := by
  decide +kernel

theorem audit_at198 : audit 198 = checkpoint198 := by
  calc
    audit 198 = auditBlock 197 1 (audit 197) := (block_eq 197 1).symm
    _ = auditBlock 197 1 checkpoint197 := congrArg (auditBlock 197 1) audit_at197
    _ = checkpoint198 := check198

end A326169Proof

-- Audited module AntBlock199
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint199 : Colony × Nat × Bool :=
  (packedColony (fromWords 272 0x122440121c201233f00243e01223d0124bc01233c01213c0124ba0120ba0021380163c700e4bd00e2ba01603b01613a00e13a012448009d3e01263d00223a00a03a00a13900a0380121bc0063c40164430060c10162c20066bc01e1bb0061bb019ec201a241011e4200a43c0022bc01a23e019fbc01a03c00a53b00a1b9009fbb01a2ba0021ba00a2400021400063c301e441015e4201614100603e00643f0162bd01e3ba0162be00633b001e3e00a3bd0125bd00a3b9009f3c0020bc01243c00a13d005dc20163400164bd00e2bb00613d0063ba0022c30125440124c101a4be01a23f00a33e01243f00a1bd01a3be00a43b009ebb01634700e13b0164c001e0bc00e33d01e53800a2be019e4201254101a34101a1bb0063c20164c500e3c20160c200e0bd00e53c00e3b900633a00e43c00e3b801a1c40123bf01a44200a13e01a2bb00a23901223c01a5bd0122bb0121bd01a1c000a23a0061420063c100e2c001e0be0161c101e3390161bf00a2420123460021be0122bf00a03f0123bd01a43d01a2b90163c801e3c700644200e2b60122c201233e0123bb01213d00e5430160be0064bb01e33a01e1bf00df3f009e460022be002642019dc00121c10021b800e3bd0062c50063410063c001dfbe00a14101243d01634500603f015fc401e43901613e0123c3009dbd01224100a1b70161430060bf01644101e03d01a13f00a2bc00253d01e1be01e43f00e23c0063be01613f00a34000223b00a1c1011f3f00a5390020be01e4bf01e13e00dfb80063b801e340005fb800e53901a2c10022c101233d0061bd01e1ba0162bf00e23e01dec201a2c0009fb80020b800604000e2bd01de3b01e43a01a0bc015f450061be0161390020bb00a23801a03d0121c000a3bc00a33d01644001e0b801e0bf01e3bc01e23a01613601e13900223e015ec00024b800a14000633e0065be006240009d4200234201e23801633d00e2b7009ec60122ba0022420025be0160b701a3ba01a53c01604500e03f00e53d01a13a00a1b800de3d00e33e01e23b01e2c10124be00e4450122bd012441016343016049015fbd00debf00a2430122c500e2b900a0c100dec3005d410024c701a043001fc301223f00653e0060c0015cbc) (fromWords 166 0x20480023c6001f46001ec60025440024c40023440022c40023c30022c3001f430023420022420021420024410023c10022410021c1001e410024400023c00023400021c0002140002040001f40001e400024bf0022bf00223f0021bf0020bf001fbf001ebf00243e0023be0022be0021be00213e0020be00203e00263d00243d0023bd0021bd00213d0020bd001e3d00243c0022bc0021bc001fbc001e3c0026bb0025bb0024bb00243b0023bb00223b0021bb00203b001f3b001cbb0022ba00223a0021ba00203a0023b90021390020b9001fb90024380021380023b70022b70022370020b60021350025c40020c4001fc40024c3002443002043001e43001dc30020c20025c1001fc0001dc0001e3f001dbd00263c001f3c00263b001c3b0024b90020b5001fc70023c5002345001fc50025c3002543001f3d001ebd001d3d001c3c002338002035001f470024c6001f41002540001d3f001d3e001ebb0023b8001fb50020c5001fc1001cbd001e3b001fb60024480020c6002041001cc00025b80024370024c8001ec7002641001cc1001f3f0025380021b80024360021b60024c7002147001e47001fc60026400025c00021b7001e480025bf002148001cbf001d3c002137002149001c3f0021c9001c4000263f002047001eb90020c90020ca00214a0020c8002049001e46001dc5) (fromWords 93 0x62c50063c30062c301224300e44200a3420222c2026242005dc20064410063c100a34101e2c102224101a1c100a1410064c000e44000a3400162c001e2400261c00061400220c001e04000e4bf01643f00e3bf0162bf02623f01a1bf01213f0660bf04e03f005f3f00653e0064be01a3be03233e02e2be02223e0321be04213e02a0be01603e00a5bd01653d0164bd00a43d01a3bd02e33d0322bd01a1bd01e13d0220bd01203d00653c01643c01a3bc00e2bc02e23c03a1bc00e0bc00603c005fbc00a43b0063bb01233b0122bb01223b0321bb01a13b00e3ba01233a00a2ba01223a00e1ba00e13a00a33900a2b90062390061390062380060b80061c200e33f00a43e02623d00e4bc02a33c01e13c0064ba0060ba), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check199 :
    auditBlock 198 1 checkpoint198 = checkpoint199 := by
  decide +kernel

theorem audit_at199 : audit 199 = checkpoint199 := by
  calc
    audit 199 = auditBlock 198 1 (audit 198) := (block_eq 198 1).symm
    _ = auditBlock 198 1 checkpoint198 := congrArg (auditBlock 198 1) audit_at198
    _ = checkpoint199 := check199

end A326169Proof

-- Audited module AntBlock200
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint200 : Colony × Nat × Bool :=
  (packedColony (fromWords 280 0x22c50123c3011f3f00253c00223c011fbc0020b80024bc0162450161c301634000e43d01623e0164bd01633d01613d0164bb0160bb00e13701a34700253d00a23a0120bb01a0ba0021ba01e447005d3f01e63c00e23900603b00613a00e03701e1bb00a3440124c300a04101a24200a63c01a13b00223b01dec1016242015e4300643d00e2bb01e23d015fbd01e03b00e53a00e1b800dfba0162bb00e1b900e23f00e13f00244301a3c1019dc201a0c10020be00a3bf01a23d01243a01233e00a2bb005e3f0063be0165be0063ba005f3d0060bd01e43b00613e009d420123c001a43d00233b0021bd00a33a00e2c201e5430164c201e4bd01624000e33d0164400061be0163bf00643c005ebc01a2c70021bb01a44001213c0023bd01a4b80062bf01de4101654201e3400161bc00a34201a44500244201214200a03d0025bc00a33900a2ba00a3bc00a33801e1c30163c001e44100613f01e2ba00e23801623d01e5bc0162bc01e1bc0161c100623b0021c200244100234001a03e0122410123b901223f00624301634700e1bd01e2be00e03e01e3bc01643e01e2b801a34801244700a3c20023360162c301633f01e3ba01e13c00a4c301213e00253b0123ba01a13f009ebf005e4700e2bd006643015dc101e1c000e1b700a33d00a24500a2c100244001203e00e14001e43c0123c5009fbf0120440124b90121be01e3c2005dbe01e2400061b801a0c300213f0124c10120bd01e13e0062bd00653e01a13e0124bf0022bc00243e01a0bf00634100e23a0061c201df3e00e53800e0bd01a43f01a0be00203800243801a2c0009f380025b901e2c00062c201633e00223d01a13a01233f0022be011f4201e2bf00dfb70060b90020c000233d019dbb0124ba01e0bb019ec500223e0121b90060bc00e23701e03c01e1bf00e3bb00e33c0124c001213801a03f01243c01a1ba01a0b601a0b900623f019e400064b900614100a2be00a53e00a1c000dd4100e3410122b801a2bd00a237005ec701e2b900e2410065bf01a03701e3b901e53b019fc50020bf0025bd01e1390061b9009dbd0023be01a1bb0123410164bf0024c50162be01e44001a2c30120c9019f3d009e3f00e2420162c600233900e0c0001f43009cc100e4c6016044005fc401e23e00a4be00a040019c3c) (fromWords 184 0x23c80023c70023470023460024c50024450022c5002045001f450023c40022440021c4002343002243002143001fc3001ec30026420024420023c20022c20021c2001ec2001e42001dc2001d420025410024c10023410022c10021410020c1001d410024c00022c00022400020c0001ec000243f0023bf00233f00213f00203f0025be00253e0024be00233e00223e001fbe001e3e0025bd00253d0024bd00233d0022bd00223d00203d001fbd0026bc00253c0024bc0023bc00233c00223c00213c0020bc00203c001cbc00253b00233b0022bb00213b0020bb001fbb0024ba00243a0023ba00233a00213a0020ba0025390024390023390022b90022390021b90024b80022380020b8002038001fb80020b70022b60021360020480023c6001f460024c40023440022c4001f43001e41001f40001e40001fbf001e3c0026bb0025bb001f3b001cbb0020b9001fb90024380023b70022370020b60021350025c40020c40024c3001e43001dc30025c1001fc0001e3f00263c00263b001c3b0024b90020b5001fc70023c5001fc50025c3001f3d001ebd001d3d001c3c002338002035001f470024c6001f41002540001d3f001fb50020c5001fc1001cbd001fb60020c6002041001cc00025b80024370024c8001ec7002641001cc10024360021b6002147001e47001fc60026400025c0001e480025bf002148001cbf001d3c002137002149001c3f0021c9001c4000263f002047001eb90020c90020ca00214a0020c8001dc5) (fromWords 99 0x62450064c30062c301224300e4420063c200a3420222c202a2420061c2005dc200a4410063c100e34101e2c102624101a1c100a1410064c001244000e3400162c001e24002a1c00061400220c001e04000e4bf01643f0123bf00e33f01a2bf02a23f01a1bf01613f06a0bf04e03f00653e0064be00e43e01a3be03233e0362be02623e0361be04613e02e0be01a03e00a5bd01653d0164bd00e43d01a3bd03233d0362bd02a23d01a1bd01e13d0260bd01203d005f3d00663c0065bc01a43c01e3bc02a33c0122bc03a1bc01e13c00e0bc00603c00653b00a43b0063bb01233b0162bb01223b0361bb01a13b00603b0064ba0123ba01233a00e2ba01223a0121ba01213a0060ba0064b900a33900a2b90062390061b90061390060b900623800603702a23c00a4bc), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check200 :
    auditBlock 199 1 checkpoint199 = checkpoint200 := by
  decide +kernel

theorem audit_at200 : audit 200 = checkpoint200 := by
  calc
    audit 200 = auditBlock 199 1 (audit 199) := (block_eq 199 1).symm
    _ = auditBlock 199 1 checkpoint199 := congrArg (auditBlock 199 1) audit_at199
    _ = checkpoint200 := check200

end A326169Proof

-- Audited module AntBlock201
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint201 : Colony × Nat × Bool :=
  (packedColony (fromWords 295 0x22450124c30123c2011dc201253e0124be00243e011f3d01203c0023bb0122bb0124ba00223a01213a0120b900e2c40163c4015f4000e53b00e23b015fbd00e0b700e4bb01a1c501a14301a2c00024bd0122be01253d0123bd01a0bd01a43b01213b00a0b701634800e53c00e23901e0ba0160bb0061bb0124c7001dbf01a5bc00a1b9009fbb0021ba0020b701223b00634501e4c200604201e24100663d01613c00623c011f4101a1c2011ec300a3bd00a23b01a1bd01203d0120bb0025ba00223800203a01233b00a1390022bf00a0bf00644401e3c0015dc30160c20060bf0063c001623e01e43901e33d0062bc001ebf00a33e01263e00243a001fbd00a03d0124bb00a0be005d430163c101e43c00e33a0061be00633b00a2420125c301a44201a43d0122c000a2bd01a3c000a13e01243f00a3bc009e3c01e2c60061bc01e43f01e13b0063be0164b900a23f019dc101a4c20123c001a13c00e34101644600e44101614300603e0065bd00633a00e2b90063bd00633901224301a3400124c10021bf01233a00a1b80122bd01263c01a23c01223c01a14100a1bb00e1c100644200634101e03d0162420163ba0162400022c30123c700223d01233e0020be01a33c01a3be01233801e3470164480063c300633701a2430123bf01a33a01a0bc0064c401613f00e53a01e3b901614000debe001ec700a23d00a5c3019d4101224000223700633e00e2440062c200644101603f0021c00124bc01e3c4005fc001604501e4b80161bf01a342009d3e01a1c000a13801e0c200e13e01e4c00160be0121be00233d0025be01e13d0164c00062bd00643f01e0be0023c10022ba002242011fbe0025b800213d01644001e0bd00e03700e4370162c100df370065ba01a2400023420123be00e23c01613b01e33e0062bf015f4301233f00203700213900e0bf00e33c01ddba01e4b901a03b01dec400e23d01e1b800213c00a1b7019fbc01223f00243b00a2bc01e4bf01613901604001643d01e1b90160b70160ba00a1bf015e410025390021c100e2bd00653f00e1bf009cc100a2c10162b90162be006238001f4701a2390022c100263f01e03601243901a4bb015fc60060c000e5bc0121b900223900ddbc0063bf01e1ba01e34001a43f00e4c401a23e0124c001e2c201e0c8015f3e005e400022c201a24600e33800a04000df42005cc200a446019fc4009f4401a1be0064bf00e03f015c3d) (fromWords 175 0x23480024470022c70022c6002245001ec5002044001fc40026430025430024430023c30022c30021c30020c30025420024c2002342002242002142001f420024410023c10022410021c1001ec1001dc10024400023c00023400021c00021400020400024bf0022bf00223f0021bf0020bf001f3f001ebf00243e0023be0022be0021be00213e0020be00203e001f3e001dbe00243d0023bd0021bd00213d0020bd001dbd0025bc00243c0022bc0021bc001fbc001ebc0024bb00243b0023bb00223b0021bb00203b001dbb00253a0022ba00223a0021ba001fba0025b90023b90021390025380022b80021b8002138001f380021b7002037001fb70023360023c80023c7002346002045001f450023c40022440021c4002343002143001fc3001ec3002642001ec2001e42002541001ec0001fbe001e3e0026bc001cbc001fbb002539002439001fb80020b70022b60021360020480023c6001f460024c40022c4001f40001e3c0026bb0025bb001f3b001cbb001fb90023b70021350025c40020c4001dc30025c1001fc000263b001c3b0020b5001fc70025c3001ebd001d3d002035001f47001f41002540001fb50020c5001fc1001cbd001fb60020c6001cc00025b80024370024c80026410024360021b6002147001fc60026400025c0001e48002148001cbf001d3c002149001c3f0021c9001c4000263f002047001eb90020ca00214a0020c8001dc5) (fromWords 96 0x64460065c30062c301224301244200e3420262c202e2420061c200a44100a3c100e3410222c102624101a1c100a1410064c00124400063c000e3400162c001e24002e1c00061400220c00220400124bf01a43f0163bf00e33f01a2bf02e23f01e1bf01613f06a0bf05203f01e3be03a33e0362be02623e03a1be04613e0360be01a03e00a5bd01653d0164bd00e43d01e3bd03633d03a2bd02a23d01a1bd02213d0260bd01603d005fbd00663c00a5bc00a4bc01a43c01e3bc02e33c0122bc03223c03a1bc02213c00e0bc00653b0064bb00e43b01633b01623b0361bb01a13b00603b0123ba01a33a00e2ba0161ba0060ba0064b900a33900e2b900a23900a1b900a1390063380062380061b80060b700603700a43e0122bb00e23a00e13a), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check201 :
    auditBlock 200 1 checkpoint200 = checkpoint201 := by
  decide +kernel

theorem audit_at201 : audit 201 = checkpoint201 := by
  calc
    audit 201 = auditBlock 200 1 (audit 200) := (block_eq 200 1).symm
    _ = auditBlock 200 1 checkpoint200 := congrArg (auditBlock 200 1) audit_at200
    _ = checkpoint201 := check201

end A326169Proof

-- Audited module AntBlock202
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint202 : Colony × Nat × Bool :=
  (packedColony (fromWords 303 0x24460125c30021c200263c00253b0024b90023380120b700e2440164c40163c3015dc301653f0164bf00e43d015f3e01603d00e3ba0162bc0164bb00e23901613b0160ba00a244012444011fc00025bb00a1bb019f3d00a03700a43b01e1c401614401e2bf0064be01e2bd01653e01e3bc0160be01643c01613c0060b80123c80025bc0022b901213a01a03b00223b0164c8005dc00165bd00e1b8005fbc00e1b900e0b601e23a00a2c501a442009fc201a1c100a5bd01a0bc00a1bc01df4001e1c101dec20063be00623c0161be01603e0160bc0065bb00623900603b01633c00613a00e2be0060c000a3c401a340011e4301a04200213f00244001a1be01a3b90123bd00233c00debe00e33d01663f00643b005fbe00e03c01e4ba0060bf009cc301244101a3bc0023ba00223e00a2bb00624301e5c201e44101643e0162c100e2bc0163c100613f01644000e3bb005e3d01a24600223c0124bf0121bb00243e01a439006240015dc20164c301e3bf01e13b0023c101a3c600a3c10121c30020be00a53d00a2ba00233900243d00a2b90162440163410164c200e1be01633b0061b90162be01663d01e23b01623d01e1400061bc00a14100a3c200a2c10120bd0122c201a33a01a1c000e2c201e3c600623e01633f00e0bd01e33b0163bf0163390123c701a3c800244300a2b701e2420163c001e33901e0bb00254401a0bf00a4ba01a3390121c0001f3e005ec800e23c0065c401dd4001624100623800a2be00a1c400a2420024c1019fbf00e1bf0164bd01a3440020400120c501253801223f01634300dd3d0161c100613901214200a0be01254001213e01e1bd00633e0065bf01a0bd01a44000a23d00a3bf01a03e00e3c000e2b900e24101dfbd00e5b700e13c0124c001a03d009fb700a3b701a241001fb700a53a01e23f00e34101e3bd0022bc01a0bb0123be00233f019ec301634000e03600e13800a03f0023bc011e3a01253901603c011f440022bd01a13800613d0061b8015fbd01e23e00e43a0062bd01a43f0121b90120c00124bd01223901213701a03a0061c0019dc100e53800e1c000233d00a4bf00a13f00dcc000e2c001a23901233e00a1b800df4601e2380062c200e63e0120b601e4380164bc01204600a04000a53c0161ba00623a001e3c00a33f01a13a01a2c001e43e00a44401e23d0164c101234201a048011fbe009dc00062c301e2450023b8006041009ec2009c4200e445015fc500df430161bf00253f0020bf019bbd) (fromWords 187 0x24480024c7002347001ec70024460022460023450021c5002444001f44001ec40024c3002243001f43001d430024420023c20022c20021c20020c2002042001dc2001cc20024c10023410022c1002141001e41001d41001cc10024c00022c00022400020c0001e4000253f00243f0023bf00233f00213f00203f001dbf00263e0025be00253e0024be00233e00223e001ebe001d3e00263d0025bd00253d0024bd00233d0022bd00223d00203d001fbd001f3d001c3d00263c00253c0024bc0023bc00233c00223c00213c0020bc00203c001dbc00253b00233b0022bb00213b0020bb0025ba0024ba00243a0023ba00233a00213a0020ba00203a001dba0024b90023390022b90022390021b90020b90024b8002338002238002337002237001f370020360024470022c7001ec50020440026430025430024430021c30020c3002542002142001ec1001f3f001dbe001dbd001ebc001dbb001fba0025b90025380022b8001f38001fb70023360023c8002346001f450021c4002343001fc3002642001ec2001e42002541001ec0001e3e0026bc001cbc001fb80022b60021360020480023c6001f460026bb0025bb001f3b001cbb001fb90023b70021350025c40020c40025c100263b001c3b0020b5001fc7001ebd001d3d002035002540001fb50020c5001fc1001cbd001fb60020c6001cc00024c80026410024360021b60021470026400025c0001e48002148001cbf001d3c002149001c3f0021c9001c40002047001eb90020ca00214a001dc5) (fromWords 101 0x64440062440061c40062c301224301244200e34202a2c2032242005ec20064c100a44100e3c10123410262c102a24101a1c100a1410064c001644000a3c000e34001a2c001e2400361c00061400260c002204000653f0164bf01a43f01a3bf01233f01a2bf02e23f0221bf01613f06e0bf05203f00e43e0223be03e33e03a2be02a23e03e1be04613e03a0be01a03e005fbe005f3e00e5bd01653d0164bd00e43d01e3bd03633d03e2bd02e23d01a1bd02213d02a0bd01603d005fbd00a5bc00a4bc01a43c0223bc03233c0162bc03223c03a1bc02613c00e0bc00603c0064bb00e43b01633b0122bb01a23b03a1bb01a13b00a03b0064ba0123ba01a33a00e2ba01223a0161ba01213a0060ba00e33900e2b901223900e1b900a13900653800a2380061b80061380060370060b6), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check202 :
    auditBlock 201 1 checkpoint201 = checkpoint202 := by
  decide +kernel

theorem audit_at202 : audit 202 = checkpoint202 := by
  calc
    audit 202 = auditBlock 201 1 (audit 201) := (block_eq 201 1).symm
    _ = auditBlock 201 1 checkpoint201 := congrArg (auditBlock 201 1) audit_at201
    _ = checkpoint202 := check202

end A326169Proof

-- Audited module AntBlock203
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint203 : Colony × Nat × Bool :=
  (packedColony (fromWords 314 0x2244011fbd0025bc00243c01203c0124ba0120ba0123390125380020370020b600e4450165c400e1c100e63b00e53a00e4b800e3370160b80022c401a44401a343019d430125bf01a43f0024bd019ebe0120bd00a33a01a23c01a43b00a1b90121bb01213a00e24301e443015fc100e5ba00e1ba015f3e00e03600e43a01a14401a0c401233f00253e01a23d0125be01a33c01a03e01a3bc0121bc00a03801e3c70065bd00e2b801e13901e03a00623c012548009d4001263d002238009f3c00a1390021360122ba00e2c401644300dfc101e1c00065be0160bd00e1bb011fc0012241019e4200a33e0022bc01a13e019fbe01213c00263b0022b9009fbb0123bc0021ba00233e00214000e3c301e33f015e4401604300e13e00644101e1bd01e3b80163be00e33b009e3e00a2bd01a5bf00a3bb009f3e009fbc01a43a00a03f00dcc20164420163bd00e3b900e23d0062bc0022c30126420124c101a3be01234100233c01a3410021bf01a3c000243b009dbd01624700e23b0164c00161bc00643f01e4380022c0011e4201254301a33f01a0bb0063c20163c700e3c001e1c20060bf00653e00e2b900e33800643e0062ba01a1c40123c101a44200223e0123bb00223901a23e0126bd0122bb0122bd0121c000a13c0061420063c30062c20160be01e2c101633b01e1bf00a24201a3460022be0123bf00213d01a2bb01243f0123b90163c80163c900e44200e2b60122c201a34001a2b901a03b00654501e0be0064bb01633a0161c1005f3f009e4800a1bc002644011dc001a1c10022b800e2bd0061c500e24100e4c001dfbe00223f01253d01e34300604101e0c401e5370162400123c3009cbd01a14100a0b901e14100e0bd01e53f01613f01223d0023be00a53f01e0bc01e43f00623e0063c001e03d00244000a2390022c1019f3d00263700a0bc01e4bf01603e005fb80063b801e24000dfb600e5390122bf00a2c101243d0062bd0160bc0163bf00e33e01dec201a2c0009fb60021b800604000e3bb015e3b01653a0120bc01df4300e2bc01e13700a0bd00a13801203d01a1be00a3ba00233d01644001e1b801e0bf01e4bc01e23801613801603b00a14001ddc000a4b800224000e33c00e4be006140009c4000a24001623a01e33d00e1b7009ec601a1b800234200a5be0160b70124b801253c01604700e03f00653d01a13a00a1ba005e3d00634001613b0162c10124be00644501a1bd012541016343016049015fbf00ddbf00a2430122c50063b9009fc1005ec300dc410024c5019f45009ec301a13f00e53e0060c001dbbc) (fromWords 193 0x1ec80023c70020460024450022c5002245001fc50025440024c40023c40023440022440021440025c30023c30022c3001ec3001e43001dc3001cc30025c20024c2002342002242001fc2001c420024410023c10022410021c1002041001dc10024400023c00023400021c0002140002040001fc0001f40001dc0001d4000263f0025bf0024bf0022bf00223f0021bf0020bf001fbf00243e0023be0022be0021be00213e0020be00203e001fbe001f3e00243d0023bd0021bd00213d0020bd001e3d001bbd0025bc00243c0022bc0021bc001fbc001e3c0024bb00243b0023bb00223b0021bb00203b00253a0022ba00223a0021ba001e3a0025390024390023b90021390024380023b80021b80021380020b80025b70022b70021370020b70020370020b60024480024c7002347001ec70023450021c5001ec4001d430020c2001cc2001e41001d41001cc1001e40001dbf0025be001d3e001c3d001dbc0025ba001dba0020b90024b8002337002237001f370024470022c7001ec50020440026430025430020c3002542001ec1001f3f001dbe001dbd001ebc001dbb001fba0025b90022b8001f38002336002346001f45001fc3002642001e42002541001ec0001e3e0026bc001cbc001fb80022b60021360026bb001f3b001cbb001fb90021350020c40025c100263b001c3b0020b5001fc7001ebd002035001fb5001fc1001cbd001fb60020c60026410024360021b60021470026400025c0001e48002148001cbf001d3c002149001c3f0021c9001c40002047001eb90020ca00214a001dc5) (fromWords 103 0x64440061c40063c30062c301224301644200e34202e2c2032242005ec20064c100a44100e3c101234102e2c102e24101e1c100a141005fc100a4c001a44000e3c001234001e2c00262400361c00061400260c002204000a53f0164bf01e43f01a3bf01233f01a2bf02e23f0261bf01613f0720bf05203f0065be0064be00e43e0263be03e33e03a2be02e23e03e1be04a13e03a0be01a03e005fbe009f3e00e5bd01a53d0164bd00e43d01e3bd03a33d0422bd03223d01a1bd02213d0320bd01603d00a4bc0223bc03633c0162bc03623c03e1bc02a13c0120bc0064bb01243b0063bb01a33b0122bb01a23b03e1bb01a13b00a03b00653a00643a0123ba01e33a0122ba01223a0161ba01213a0063b90122b901223900e1b900e1390064b80063b800e23800a1b800a1380065bc01643c00a339), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check203 :
    auditBlock 202 1 checkpoint202 = checkpoint203 := by
  decide +kernel

theorem audit_at203 : audit 203 = checkpoint203 := by
  calc
    audit 203 = auditBlock 202 1 (audit 202) := (block_eq 202 1).symm
    _ = auditBlock 202 1 checkpoint202 := congrArg (auditBlock 202 1) audit_at202
    _ = checkpoint203 := check203

end A326169Proof

-- Audited module AntBlock204
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint204 : Colony × Nat × Bool :=
  (packedColony (fromWords 323 0x24440021c4002442001ec2011fc10024bc01203b0124b80125bc00e243015fbe00e5bb00e43b01603d0164bb0160bb01633a01653900e03600e0b500a3c501a54400a14100a5bb00a4ba00a43800a2b70121380062c501e44301e342015d4401e5be01e43e0064be01debd01e0bc00e33901e23b01643c00e1b801e1ba01613b0022c30124c301204100a53a00a13a011fbe0020b60024ba0161450160c501634000653f01e23c01e5bd01e33b01603f01e3bb01e1bb00e03701a34700a53d00a23801a0b90120ba00a1bc016549005d4101663e00623900df3b00613a00e13501e2b900234401a3c3009f4101a14000263e01213d00a13b01dfbf01e240015e4300e33d00e2bb01613f015fbf01613d00e63a0062ba00dfba0163bd00e1b900633f00e13f00a3430123bf019dc4019fc300a0be0024c101a13d01a33801243e0023bb005e3f00e2bc0165c00063bc005f3f005fbd01e43900e03e009c4201a3c201243d00a3390022bd00233c00e2c201e6410164c20163bf01634200633d01e34000e1be0163c100e43a005dbe01a1c700a1bb01a44001223c00a3bf01a3b80062c101de4101e54201e33e01e0ba00a34201244700a34001224200213f00a4be0023390023b80024be00233a01e1c301e3c001e44100623f01e3ba00623a01e23d0166be0162bc0162be01e1bf00e13b00a0c200244300a24201213e01234101a2bb01a13f00624301634700e2bd0163c000e13c01e2ba01644001e3b801a34801a3490024c200a2360162c301634101e2b801603c00a4c501a03e00253b01a2ba012241001fbf005e490061bd00664501ddbf0161c200e2b700233d00224500a1c1002540019f3e00e23e01653e0123c30020c101a0440125b701a1c001e3c2005cbe01e1400060ba0121c100a03d0125bf01a0bf01623e00e3bd00e53e01213c0124bf00a1be0024400120bd00e43f00e2380062c201df3c00663800e0bb01a43f0120be0020380024380122c0009f3600a4b901e2be00e2c001e43c00a23d01a03c01a33f0023be011f4201e2bf005fb700e1b70020c000a33b019dbb0125ba0160bd011fc300a23c01a0b70060be00613901603e0161bf00e3b900633e0124c001a13801a03f01253c0122b80121b80120bb006141019d400064b90062410023bc00253e0021c0005c4100e23f0122ba0123bd00223700dec50161b900e3410065bf01213701e4b701653d0120c70020bf00a4bd01e1390061bb001ebd0023c001a0bb01a2410164bf0024c50161be01e54001a2c3019fc901203f009d3f00e24201e2c4002439005fc2001f43001cc10064c6015f46005ec401e13e0025be00a040011c3c) (fromWords 181 0x23c90020490025480023c8002247001ec60025450024c50026440025c40024440022c40021c4001e44002443002343002243002043001f430024420023c20022c20021c2002142001ec20024c10023410022c1002141001c410024c00022c00022400020c000253f00243f0023bf00233f00213f00203f00253e0024be00233e00223e001ebe0026bd00263d0025bd00253d0024bd00233d0022bd00223d00203d001fbd001f3d00253c0024bc0023bc00233c00223c00213c0020bc00203c001f3c001bbc00233b0022bb00213b0020bb001fbb001e3b0024ba00243a0023ba00233a00213a0020ba00203a0023390022b90022390021b90025380023380022380020380026370025370021b7002036001ec8002046002245001fc50025440024c40023c40023440025c3001e43001dc3001cc30025c20024c2001fc2001c42001dc1001f4000263f001bbd001e3c001e3a0024390025b70022b70024480024c7002347001ec7002345001ec40020c2001e41001d41001cc1001e40001d3e001c3d001dbc001dba002237001f370024470022c7001ec50020440026430020c3002542001ec1001dbe001ebc001dbb001fba0025b9001f38002336001fc3001ec00026bc001cbc0026bb001f3b001cbb001fb90021350025c1001c3b0020b5001fc7001ebd002035001fb50020c60026410024360021b60021470026400025c0002148001cbf001d3c002149001c3f0021c9001eb90020ca00214a001dc5) (fromWords 108 0x64430063c300a2c30122430064c201234202e2c20362420064c100a44100e3c101634102e2c10322410221c100a14100654000a4c001e4400123c00163400222c002624003a1c00061400260c00220400065bf00a53f0164bf02243f01e3bf01633f01a2bf02e23f0261bf01e13f0760bf05203f005fbf00663e00a5be00653e0064be00e43e0263be04233e03a2be03223e0421be04a13e03e0be01e03e005fbe009f3e00e5bd01e53d0164bd00e43d0223bd03a33d0422bd03623d01a1bd02213d0320bd01a03d005ebd01643c0223bc03633c01a2bc03a23c03e1bc02e13c0120bc0064bb01243b00a3bb01e33b0162bb01a23b0421bb01e13b0060bb00653a00643a0123ba02233a0162ba01223a0161ba01213a0060ba0064390063b900a3390122b90122390121b901213900a3b800e23800e1b800a1380124420064bc00603b), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check204 :
    auditBlock 203 1 checkpoint203 = checkpoint204 := by
  decide +kernel

theorem audit_at204 : audit 204 = checkpoint204 := by
  calc
    audit 204 = auditBlock 203 1 (audit 203) := (block_eq 203 1).symm
    _ = auditBlock 203 1 checkpoint203 := congrArg (auditBlock 203 1) audit_at203
    _ = checkpoint204 := check204

end A326169Proof

-- Audited module AntBlock205
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint205 : Colony × Nat × Bool :=
  (packedColony (fromWords 330 0x12141002540011ebd00253a01243a0022ba0023b800e44300e1c300e44100dec1015fc200e4bb01603c0164b90165bd00a1c3019f3e00263b0024bb0120bd01a43b01213b0123ba01a4b9009fb600a03500e3c401654500614200e5ba0064bb00e4370062b801613900a24501a3c30123c2019cc401263e0124be00253e019e3d01a03c00a2b90122bb01a3bc00223801223a0121bb0062c40164c401604200e53900613b015fbf0060b700e4b901a0c501a04501a2c00025bf01a1bc01a53d01a2bb0120bf01243b01223b0020b701634800653e00623901e0b801e0b900e1bb01a4c9001dc101a5be0022b9009ebb0021ba00a0b501a23900e34301e3c200df4001e13f00663f01613e00613c01203f01a1c0011ec300a2bd00a23b0121bf019f3f01a0bd0026ba00a23a009f3a01a33d00a1390023bf00a0bf00634401e3be01ddc3015fc400e0bd00e4c001e13c01633901643f0063bc009dbf00233c01264000243c009ebf00203d01a3b90020be005c430163c301643e00633a00e2bc00e33b00a24201a5c101254201243f01a2c20023bd0123c000223e01a34100a3ba001e3e01e1c600e1ba01e43f01e23b0063c001e3b7002341019dc101a4c201a2be01a03a00e34101e44600e33f01624300e13e0064bf00e3380063b900e4bd00e3390122430124400124c100a1bf01a33a00a1ba01a1bd01a63e01a23c01a23e01223f00a0bb0060c300e44200e24101613f01e3400162bc0161400022c30123c700a23d01a34000a0bc01233a01a3c001243801e34701e34800e4c100e23501a2430123c10123380120bc0064c601e03d00653c01e2b9016242005fc0009dc900a13d00a5c5011e3f01224200a23700e33c00e24400e1c000654101df3d00a1be0125be0163c40060c201604501e5b601e1bf01a342009c3e0121c000213a0161c200603e0165c001e0be0122be00243d00a4be01e13b0164c000e1bd0064410160be00a3bf00a1b8002342019ebc00a5b800a03b0164400160bf00e03700643901e2bf00df3500e4b801233e00a2400124bc00623e01603d0163400063bf015f4301233f009f3700a13700e0bf00633c015dbc0165bb01a03d01dfc200623d01e0b600a03e00a0b9019fbe01a13f0024390023be01e4bf01e13701604001e53b0162b90161b901e0ba0021c101dd3f00a43900a1c100e3bb00e53d0061c1001cc10022bf0162bb0163be00e236009e4501223900a2c100a53f0161380125370125bd0160c80060c00064be0121b900a13b00debc0063c10160bc01e24001a43f00e4c401a13e0125c001e2c201dfc801e03e00dd3e0022c201a24400e43800204200df4200dcc000a446019ec6001f440121be0065bf00e03f015c3d) (fromWords 189 0x2549002349001fc9001e490023480021c70020c70024c6001f460026450023c50022c50021450020c5001dc4001d440024c30023c30022c30021c3002342002242001f420024410023c10022410021c10020c1002041001fc1001f410025400024400023c00023400021c0002140002040001d400025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001e3f001dbf001d3f0026be00263e0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001cbe00243d0023bd0021bd00213d0020bd0025bc00243c0022bc0021bc001c3c0025bb00253b0024bb00243b0023bb00223b0021bb00203b00263a0025ba00253a0022ba00223a0021ba0025390024b90023b90021390020b90026380024b80024380023b80022b80021b80021380024b70021370020b7002037001fb70022360020b6001f360023c90020490025480023c8002247001ec60025450026440025c4001e44002043002142001ebe0026bd00263d001f3d001bbc001fbb001e3b00203a002538002637002537001ec8002046001fc50024c40023c40025c3001dc3001cc30025c2001dc1001f4000263f001bbd001e3c001e3a0024480024c7001ec7002345001e40001d3e001c3d001dbc001dba001f370022c70026430020c3001ec1001ebc0025b9001f38002336001ec00026bc001cbc0026bb001cbb001fb90025c1001c3b001fc7002035001fb50020c60024360021b6002147002640002148001cbf001d3c002149001c3f0021c9001eb90020ca00214a001dc5) (fromWords 116 0x64460064c40063c40062440064430063c300a2c30122430064c20124420163420322c203a24200604200a4c100a4410123c101a34102e2c10322410221c1005dc100e4c001e4400163c00163400222c002a24003e1c00061400260c00220400065bf00a53f01a4bf02243f01e3bf01a33f01e2bf02e23f02a1bf01e13f07e0bf05603f005fbf00663e00a5be00653e00a4be00e43e02a3be04233e03a2be03623e0461be04e13e0420be02203e005fbe009f3e00e5bd02253d0164bd00e43d0223bd03a33d0422bd03623d01e1bd02213d0360bd01e03d0064bc01643c0263bc03633c01e2bc03a23c03e1bc03213c0160bc005ebc0064bb01243b00a3bb01e33b0162bb01e23b0461bb02613b0060bb00603b0163ba02633a01623a0161ba01213a0060ba0064b900643900a3b900e33901a2b90162390121b90161390060b900643800633800e23800e1b800a1380061370061410122ba0063b8), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check205 :
    auditBlock 204 1 checkpoint204 = checkpoint205 := by
  decide +kernel

theorem audit_at205 : audit 205 = checkpoint205 := by
  calc
    audit 205 = auditBlock 204 1 (audit 204) := (block_eq 204 1).symm
    _ = auditBlock 204 1 checkpoint204 := congrArg (auditBlock 204 1) audit_at204
    _ = checkpoint205 := check205

end A326169Proof

-- Audited module AntBlock206
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint206 : Colony × Nat × Bool :=
  (packedColony (fromWords 342 0x24460124c4011dc100224001263e011f3e01243d011ebc0022bb00233a0120b900214101614200e53f015ebe00e53901643b00e2b900e3b70024c300a14300a3c1009e41019f4200a43b019fbc01253901a53d0061c4015f3f00663c00e4ba01e0bc01643c01613c0163bb0164ba00dfb500603600a3440125c50021c200a53a00253b0024b70023380121b900e2440163c40163c301dcc301e63d0164bf00653f01de3c01e03b00e2b80162bc01e3bb00623901e23901e1ba00a244012544019fc200a4b900a0bb01203f00213700a4390160c601e04401e2bf00e5be0161bd01e53c01e2ba01e0be01e43a01e23a00e0b60123c800a4be00a1b901213801a03900a13b01e4c800ddc00165bf0062ba00deba00e1b900e0b401e2380023c3012442009ec00121bf0026bf0121be00a0bc0160400161c1015ec400e2bc00623c01e1be015f400160be0066bb00623b00df3901e33c00613a0063c00060c000a2c401a33e019d43019f4400a03d0025400121bc01a2b901a3bf00a33c005dc000633d01e63f00e43b00debe00603e0163ba00e0bd009bc30124430124be00a2ba00a23c0023bb0062430165c201654301644001e2c100e3bc01e3bf00623f01e34000e3b9005e3f01224600a13a0124bf01a1bb002440012437006342015dc201e4c10162bf01603b0023c10124c60023bf01a1c300a0be00253f0023b800243900253d0023b901624401e43f0164c20061c001e3390061bb0161be01663f01e23b01e23d01e23e00e0ba0021430024c200a1c101a0bf01a2c001233c0121c000e2c20163c800e23c01634100e0bb01633b0163c101e4370123c701a2c80025410022b501e24201e3c00163390160bd0025460120bd00a4bc0123390122c2009f4000ddc800613e00e5c401de3e01e24100e2360023bc0022c400a14000a4c1019ebd0061bf01e5bd01244400a042019fc501263601a13f01634300dc3d01e1bf00613b01a1420020be01a54001a03e01e2bd00e43c00e4bd0121bb01a44000a13d0024c101213e00e3be0061b900e341015ebd00e5b700603c0124c001213f009fb700a3b901a23f001fb500a43801633f00e23f0164bd00a1be019fbd0123c000a33f019ec3016340005f3800613800a03f00a2bc011e3c01263b01e03c01204200a1bd01a03600603f0060ba015fbf01e13e00643a00e3bd01a43f01a0b70120c001a4bb01a23901a13901213a00e1c0019cbf00e4380061c200a33b0025bd002241005cc200e2be01a23b01243e00a1b600de4401623a00e2c000e53e0121b801e5360165be01a04800a04000a43e0161ba00e13a009e3c00244101a03c0122c001e43e00a44401613f0165c1012342012048019fbe009cbe0062c301e24300a3b8006043009ec2001d4000e445015ec7005f4501e1bd00263f0020bf011cbd) (fromWords 194 0x24c9001dc90020c8001fc80023c70023470024460021c60025c5002245002045001e450023440022c4002244001fc4001f44001cc4002443002343002243001f43001ec3001c430025420024c20024420023c20022c20021c20020c2002042001fc20025410024c10023410022c1002141001cc10025c00024c00022c00022400020c0001fc0001cc000253f00243f0023bf00233f00213f00203f001ebf00253e0024be00233e00223e001e3e001c3e0025bd00253d0024bd00233d0022bd00223d00203d001ebd001e3d00253c0024bc0023bc00233c00223c00213c0020bc00203c00263b00233b0022bb00213b0020bb001ebb0026ba00243a0023ba00233a00213a0020ba001f3a0024390023390022b90022390021b90025b80023380022380020b80024370023b70022370025b6001fb60022350020b5001f35002549002349001fc9001e490021c70020c7001f460026450023c50022c5002145001dc4001d440024c30020c1002041001fc1001f41001d400026be001cbe0025bc001c3c00263a0026380024b7001fb7001f360023c90020490025480023c80022470026440025c4001e44002043001ebe0026bd00263d001bbc001fbb001e3b002538002637001ec8002046001fc50025c3001cc30025c2001bbd001e3c001e3a0024480024c7001ec7002345001e40001dba0022c70026430025b9001f38002336001ec00026bc001cbc0026bb001cbb001fb9001c3b001fc7001fb50020c60024360021b6002147002148001cbf001d3c002149001c3f0021c9001eb90020ca00214a001dc5) (fromWords 120 0x64440063c400a24400644300a3c300a2c301624300a4c201244201a3420362c203a24200a04200e4c100a4410163c101e34102e2c10362410261c100654000e4c002244001a3c00163400262c00421c000614002a0c0026040005f4000663f0065bf00a53f01a4bf02243f0223bf01e33f01e2bf03223f02e1bf01e13f0820bf05a03f005fbf00e5be00653e00e4be01243e02a3be04233e03a2be03623e04a1be05213e04a0be02603e005fbe005ebe0125bd02653d01a4bd0223bd03a33d0422bd03623d0221bd02213d03a0bd01e03d0064bc01a43c0263bc03a33c0222bc03a23c03e1bc03213c01a0bc00603c005e3c0064bb01643b00e3bb02233b02223b04a1bb02613b0060bb00603b0064ba00643a0163ba0162ba01623a0161ba01613a0060ba0065390064b900643900a3b900e33901e2b901a2390161b90161390064380063b800633800e23800e1b800e138006137006036026240005f3e00a43d0122bb02233a), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check206 :
    auditBlock 205 1 checkpoint205 = checkpoint206 := by
  decide +kernel

theorem audit_at206 : audit 206 = checkpoint206 := by
  calc
    audit 206 = auditBlock 205 1 (audit 205) := (block_eq 205 1).symm
    _ = auditBlock 205 1 checkpoint205 := congrArg (auditBlock 205 1) audit_at205
    _ = checkpoint206 := check206

end A326169Proof

-- Audited module AntBlock207
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint207 : Colony × Nat × Bool :=
  (packedColony (fromWords 358 0x2444012244002342012042001f40001fbf0025be0022be0122bd00243c011e3c00223b0024b901223800213700203600e4450164c5015dc200e23f01663f015f3f01643e015ebd00e2ba00e3390160ba00e14001a0c200a4bf011f3e0025b901a3bb00a23900a33700e4c200e14200e3c000de4001df4100e43a01dfbb01653a01653e00a144019ebf00a5bc00253a01a03c01a3bc0121bc01a33b01a43a009f35009fb600634501e5c400e1c100e53900653c00e4b600e33701e1b800a1c401a34401a343019c4301a5bd01a43f0025bf019dbc0120bb00233801a23c01243b0022b901a1b901223a006245016545015fc300e4b80060bc01e03e00613800643a0121460120c401233f00263e01a13d01a4bc01233a01213e01a3ba0122ba00213601e3c70064bf0061ba01613901e03800613c012548001e4001a53f00a23a001f3a00a13900213401a1b80063c401e441005ec10161c00066c00161bf0060bd019fc001a141019e4400233c0022bc01223e019ec001a03e00273b00a1bb001fb901a2bc0021ba00a3400021400062c501633f01dd42015f4500603e0065410161bd0162ba0163c000633d009d400023bd0126bf0024bb009e3e009fbe01243a00213d00dbc201e44201e4bd00e2b900623d0063bc0022c301264201a4c301a3c001a24100a33c01a33f00a1bf0123c0002439009dbf01624700613b0164c001e1ba00644101e43600a2c2019d4201a44101a23f019fbb0063c20164c700e3be01e1c200e0bd00e53e0063b900e43800e53c0063ba0122c401a3bf01254200a14001a2b900a13b01a13e01a5bf0122bb01a1bd01a1be00a03a00614400e4c100e1c001e0be0162c101e33b0161c100a24201244800a1bc0123c100a03b0123bb01a34101a3b701e3c601e2c700e5400062b60122c20124400123b901a03d0065470160be0064bd01e33801e2c100df3f001e4800a0be00a544019dbe0122c10022b600e3bb00e2c300e13f0064c2015ebe00a13f01a53d016445006043015fc60166370161400123c3001cbd01223f0021bb01e1410060bf01e53f01e03d01a23d0024bc00a43d0161bc01e43f00e13c00e4c001613f00243e00223900a2c1011f3d0026370020bc01e4bf01e13e005fb800e3b801e23e00dfb400e4370123bf0022bf01253d00e1bd01dfbc0163c1006340015ec401a2c0001fb800a0b800604000e2bb01de3b01e63a019fbc01e04100e1bc01e0350020bf00213a019f3f0121be0024ba00243d01644001e0b601e0bf01e4ba01623a01e13801e139002240015cc00024b800224200633c00e5bc006242009c4200233e01e23a01643f0061b7009dc401a1ba00a24000a4be0161b90125b601a53e01e04700e03f00e43d01a13a00a0ba005e3d00644201603d01e2bf0124be00e4430121bf01a54101634301604901dfbd005cbf00a24301a1c300e3b70020c300dec100dd3f0024c5011f47009ec501223d0066400060c0015cbe) (fromWords 216 0x24c80022c8002048001dc80025460024c6002246002445001f450025440024c40024440023c40021c4002044001ec40025430023c30022c30021c3002143001d43001bc3002342002242002142001f42001ec2001dc2001cc20025c10024410023c10022410021c1001e41001dc10025400024400023c00023400021c0002140002040001f40001dc00026bf00263f0025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001e3f00263e0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e00243d0023bd0021bd00213d0020bd001fbd001cbd001c3d00263c00243c0022bc0021bc001fbc001ebc00253b0024bb00243b0023bb00223b0021bb00203b00253a0024ba0022ba00223a0021ba001eba0025390024b90023b90021390020b9002039001f390024380023b80022b80021b80021380025b70021370020b70026360025360022360020b60020360022b50020b40024c9001dc90020c8001fc80023470021c6002245002045001e45001fc4001cc4001f43001c430025420023c20020c2001cc10025c0001fc0001cc0001ebf001c3e001e3d001ebb0026ba001f3a0025b80020b80022370025b6001fb60022350020b5001f35002549002349001fc9001e490021c70020c7001f460026450023c50022c5002145001dc4001d440020c1002041001fc1001f410026be0025bc001c3c00263a002638001f360023c90020490025480022470026440026bd001bbc001fbb001e3b002538002637001ec80020460025c3001bbd001e3a0024480024c7002345001e40001dba0022c70026430025b90023360026bc001cbc001cbb001fb9001c3b001fc7002436002147002148001d3c002149001c3f0021c9001eb90020ca00214a001dc5) (fromWords 120 0x64c50064450063c400644300a3c300a2c301624300a4c201644203a2c203a24200654100e4c100e4410163c101e3410322c103624102a1c10065400124c002244001e3c00163400262c00262400461c000a14002a0c002604000663f00a5bf00a53f01e4bf02243f0223bf01e33f0222bf03623f0321bf02213f0860bf05a03f005f3f00a53e0124be01643e02a3be04233e03623e04a1be05213e04e0be02a03e005fbe005f3e005ebe0125bd02653d01e4bd00a43d0223bd03a33d03a23d0261bd02613d03a0bd01e03d00a4bc02a3bc03a33c0262bc03a23c0461bc03213c01a0bc00603c0064bb01643b0123bb02233b0162bb04a1bb02613b0060bb00603b00653a00a4ba00e43a01a3ba02233a01a2ba01a23a01e1ba01a13a00a0ba00653900643900e3b900e3390222b901a2390161b901a1390064380063b800a33800e1b80121380066370063b700624401634200604200a5be0362be03e2bd01643c01e23b00a238), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check207 :
    auditBlock 206 1 checkpoint206 = checkpoint207 := by
  decide +kernel

theorem audit_at207 : audit 207 = checkpoint207 := by
  calc
    audit 207 = auditBlock 206 1 (audit 206) := (block_eq 206 1).symm
    _ = auditBlock 206 1 checkpoint206 := congrArg (auditBlock 206 1) audit_at206
    _ = checkpoint207 := check207

end A326169Proof

-- Audited module AntBlock208
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint208 : Colony × Nat × Bool :=
  (packedColony (fromWords 368 0x123c40123c301263f001ebe01253a0020ba01243801263700224400204200e44301624500e34101604300df3f00dfbe00e5bd00e2bd0162be00e43b015e3d00e23a00e4b801623900e13600e03500a3c501a445011e4200a1bf0126bf011fbf0124be019e3d00a23a0023b901a03a00a0c00160c30064c001df3d00e5b80163bc00e23800e33600254200a0c200a340009dc0019ec10024ba019f3b0125ba01a4be00e143015ec00065bd00e53901e03b01e3bb01e1bb01e33a01e439005f36005fb70023c501264400a14100a4b900a4bc0025360023b701a1380061c501e34301e342015c4401e5bc01e43e00e5be01ddbb0160bc00633901e23b01e43a0062ba01e1b801e2390022c501a4c5019f4300253800a03c019fbe0021b800a3ba0161470160c501634000e63d01613e01e4bb01633b01e13d01e3b901e2b900613701244700253f00223a0121b90120b800a0bc01e54700de3f01e53e00623b00df3900613a0061350161b900244401a3c1009e4101224000a64001223f00213d015fc101e14001de4300633d00e2bb01623f01debf01603f00673c0061bc00dfb80162bd00e1b900634100e13f00234501a2bf011dc2011fc50020be00a4c101223d01233a01244000a2bd00dd3f00e3bc01e6be00e4ba00de3d005fbf01643b00e13c001c420124c201253d00233900a1bd00a33c00e2c201664301e4c20163c101624200e33b01e33e0061c001e3bf00643a00ddbe0122c700a0bb01a44001a13a0024c101a3b600e2c101dd41016442016240015fbc00244201254700a33e01224200a03d0025be00243900a3b80025bc00a33a0162c501e3be01e54100614101e2b800e13a01613f0165c00162bc0161be0161bf00e03900a0c400254100a14001a03e01a2410123bb01224100624301e4470061bd01e3c000603c01e3ba01e34001e3b601244601a24700a4c000a2360162c301e43f01e3b801e03c00a4c701213e00a43d0123b8012341009ebf005e490060bf00654501ddbd0162c20062b700a33b00a2430021bf00a442019e3e00e13e01e53c0124c5009fc3019f460126b70121c001e3c200dcbc01e23e00e1ba0121c100213f0125bf0120bd01e23c0064bd00643e01223c0124bf0021bc00254001a0bf00e43d00623a00e2c0015f3e00e6360060bd01a43f01a0be009f3800a3380122be0020340024b70163c000e2be01653e00a13d019f3c0124410023c0011f4401e2bf005fb90060b90020c000233b019dbb01a5ba015fbd019fc100a13c0120b500e0be00613b015f4001e1bd00e4b900e43c0124c001a03601a03f01a43a0122ba01a0b801a0b9006241011d400064b900e24100a2bc00a53c0022c200dc4100633f01a1ba01a3bf00a137005dc50161bb00e23f00e4bd01a13901e5b501e53d0120c70020bf00a3bd01e13900e0b9001ebd00a3c2019fbd01a23f0164bf0024c301e1be01e54001a2c30120c9019f3d009c3f00e2420161c40024370060c4001f41001dbf0064c6015f4800dec401623e00a5c000a040019c3e) (fromWords 217 0x1e480025470023c7002047001f470023c6002146001fc60025450024c5001ec50025c40023440022c40022440021440020c4001e440024c30024430023430022430020c3002043001fc30026420024c20024420022c20021c2002042001d42001c42001bc20025410024c10023410022c1002141001ec10026c00026400024c00022c00022400020c0001ec0001d4000253f00243f0023bf00233f00213f00203f001dbf001d3f001cbf00253e0024be00233e00223e001ebe001e3e001dbe001cbe0025bd00253d0024bd00233d0022bd00223d00203d001f3d001ebd00253c0024bc0023bc00233c00223c00213c0020bc00203c001e3c001dbc00273b00233b0022bb00213b0020bb00243a0023ba00233a00213a0020ba00203a0024390023390022b90022390021b90024b8002338002238002038001fb80024370023b70023370021b70024b60022b6002136002035002134001fb40024c80022c8002048001dc80025460024c60022460024c4002044002543002143001d43001bc3001f42001ec2001cc20025c1001e41001dc1001dc0001e3f001c3d00263c001ebc00253b001eba0020b9002039001f390022b80025b70020b70026360025360022360022b50020b40024c9001dc90020c8001fc80023470021c6002045001e45001fc4001cc4001f43001cc10025c0001c3e001ebb0026ba0025b80022370022350020b5002549002349001fc9001e490021c70020c7001f460026450023c5002145001d440020c1001fc10026be001c3c002638001f360023c90026440026bd001bbc002538001ec80020460025c3001bbd001e3a001dba0026430023360026bc001cbc001cbb001c3b001fc7002147002148001d3c002149001c3f0021c9001eb90020ca00214a001dc5) (fromWords 121 0x64c50064450062c500644300a2c301624300a4c201a4420063c201634203e2c203e24200a54100e4c100e4410163c10223410322c103e24102a1c10065c000a5400164c00224400223c001a3400262c002624004a1c000e14002a0c002604000a5bf00a53f01e4bf02243f0223bf01e33f0222bf03a23f0361bf02613f08a0bf05a03f005fbf005f3f005ebf00a5be00a53e0124be01a43e02a3be04633e03a2be03623e04a1be05613e0520be02a03e009fbe005f3e0125bd02653d01e4bd00a43d0223bd03a33d0422bd03a23d02a1bd02a13d03e0bd01e03d005e3d0065bc00653c00a4bc01643c02e3bc03a33c02a2bc03a23c0461bc03213c01e0bc00a03c0064bb01a43b0123bb02633b0162bb02223b04a1bb02613b0060bb00603b00a4ba01243a01e3ba02633a01e2ba01a23a0221ba01e13a00653900a4390123b900e3390222b901a23901a1b901a1390060b900a3b800a33800a2380121b80121380063b70063c30060ba), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check208 :
    auditBlock 207 1 checkpoint207 = checkpoint208 := by
  decide +kernel

theorem audit_at208 : audit 208 = checkpoint208 := by
  calc
    audit 208 = auditBlock 207 1 (audit 207) := (block_eq 207 1).symm
    _ = auditBlock 207 1 checkpoint207 := congrArg (auditBlock 207 1) audit_at207
    _ = checkpoint208 := check208

end A326169Proof

-- Audited module AntBlock209
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint209 : Colony × Nat × Bool :=
  (packedColony (fromWords 380 0x124c50022c501253f001ebf001fbe0122bd0025bc0022bc01203c01243a01213a0023b80163c50163c401664000debd01653b00e0b901643901663800e24300e04100a3c301a1c500a2c10120c3001fbf00203e00a53d00a23d01a23e0024bb019dbd0022ba00a4380122b900a0b6009fb50063c601e444015e4300e1be0166c0015fc001e4bd01de3c00e2390063ba01603b0060c1012143002540019ebd00a53801243c00a1b800a2b600654300e0c100e33f005dc1015ec20064bb01df3a0165bb0164bf00a0c3011f4000263d0025b90120bb01243b01223b01a2ba01a3b9001fb6009f3700e3c401e64300614200e4b80064bd00e53500e3b601e13700a14501a2c30123c2019bc401263c0124be00263e011e3b01213c0023b90122bb01a3ba00a23a01223801a1b90062c60164c6015f4400e53700603d01dfbd0061b90063bb0121c701a04501a2c00026bd01a0be01253b0123bb0121bd01243901a23900a0b701644800e53e00623b01e1b80160b90060bd01a4c7009dbf01a4be00a1bb009eb90021ba00a0b501223900644501e3c0005e4201e23f00664101624000613e0120410121c0011ec30023bd00a23b01a1bf011f3f0120bf00a6bc00a13c009f3801233d00a1390023c100a0bf00634601e2be015dc3015fc60060bf0064c201e23c01e3390164410062be009cbf00a33c01a63e00253a001ebd009f3f01a3bb00a0bc00dc4101e4c101e53c00e33800e1bc00633d00a2420126c301a44201a34101a1c200a2bb01a2be00a14001a33f0024ba009d3e0162c80060bc01e43f01613b00e4c001e3b500a241011dc10124c20122c0019f3c00e44101e54600633f01624300603e0065bf00e43800e3b70065bd00633b01a24501243e01a4c10021c101a23800a0ba0121bf01264001a23c01a13e01a13f009fb90060c500e54000e13f01e03d01e2400163bc0162420022c30124c700a13d0124400020bc01a33a0123c001243601644701e2460064c100623701a24301a3bf012438019fbc00e4c601613f00e43c0163b901e34000debe001ec900a03f0025c5011e3d01234200a23700633c0062440061c0006443015e3f0021be01a4bc01e4c4005fc4015f470166b80161c1012442009c3c01a1be00223a0161c200e13e0165c00160be01a1bc00253d00a3be01e23b0164c00061bd00654101e0be0024bd00a1ba00a240019ebe00a5b600a03d01644001e0bd00df370063390162bf0060350064b801a34000233e0125be00e13c01df3b0164420063c1015f4501233f009f3900213900e0bf00e33a01ddba01e5b9019f3d015fc200613d01e0b400213e0021bb019ec001223d0025390024bc01e4bf01e03501604001643b0162bb01e0b70160ba00a1c101dd3f00a4390022c100e2bb00653d00e2c1001cc10023bf01e1b90163c000e136001e4501a13b0022bf00a43d01e13801263501a4bd01e0c60060c000e3bc0121b900a03900debc00e3c101dfbc01e23e01a43f00e4c201223e0125c001e2c20160ca015f3e005c400022c201a14400e436002144005f4200ddbe002546019ec8001f440122be0065c100e03f015c3f) (fromWords 218 0x20c9001f480024c70024470022c70022470024460024450023450022c50022450021c50020c5001fc50024440023c40021c4001f44001ec4001c440023c30022c3001e430025420023c20023420022420020c2001e42001dc20024410023c10022410021c1001f41001d41001c410025400024400023c00023400021c0002140002040001f400026bf00263f0025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001ebf0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e00263d00243d0023bd0021bd00213d0020bd001fbd001e3d001dbd00273c0025bc00243c0022bc0021bc001fbc001f3c0024bb00243b0023bb00223b0021bb00203b001f3b001dbb0025ba00253a0024ba0022ba00223a0021ba0025390024b90023b9002139001fb90024380023b80021b80021380020b8001f380026b70026370024b70022b7002137001fb70023b60020360025b5002135002034001e480023c7002047001f470023c6002146001fc6001ec50025c40023440022c4002144001e440026420021c2001d42001bc20026c0001cbf001cbe001e3c001dbc00273b0020380023370021b70024b60022b6002134001fb40024c80022c8002048001dc80025460022460024c4002044002543001d43001bc3001f42001ec2001cc20025c1001dc1001c3d00263c001ebc00253b001eba0025b70020b70022b50020b40024c9001dc90020c8001fc80023470021c6002045001e45001fc4001cc4001cc1001ebb0026ba002237002235002549002349001fc90021c7002645002145001d440020c1001c3c0026380023c90026bd001bbc001ec80020460025c3001bbd001e3a001dba0026bc001cbb001c3b001fc7002148001d3c0021490021c9001eb90020ca00214a) (fromWords 133 0x65460064c60064450063c4006144005f440064430063c300e2c301a2430060c300e4c201a4420063c20163420422c204224200a5410124c10124410163c10223410322c103e24102e1c1006041005dc10065c000a54001a4c00224400223c001a3400262c002a24004e1c000e14002a0c002604000a5bf01e4bf02243f0263bf02633f0262bf03a23f0361bf02a13f08e0bf05a03f005fbf009f3f00663e00a5be00a53e0124be01a43e02a3be04633e03e2be03623e04e1be05a13e0520be02a03e005f3e005ebe0125bd02653d0264bd00a43d0223bd03e33d03e23d02e1bd02a13d0420bd02203d005ebd005e3d00653c00e4bc01a43c0323bc03a33c03a23c04a1bc03613c01e0bc0064bb01a43b0163bb02633b01e2bb02a23b04a1bb02613b0060bb00603b00a4ba0223ba02a33a0222ba01a23a0221ba00a0ba0065b900653900e4390163b90123390222b901e23901e1b901a13900a0b900643800a33800a2380161b80121380063b70060b700643600603500653f005fbe03e2bd0262bc00603c00e43a01a13a0063b8), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check209 :
    auditBlock 208 1 checkpoint208 = checkpoint209 := by
  decide +kernel

theorem audit_at209 : audit 209 = checkpoint209 := by
  calc
    audit 209 = auditBlock 208 1 (audit 208) := (block_eq 208 1).symm
    _ = auditBlock 208 1 checkpoint208 := congrArg (auditBlock 208 1) audit_at208
    _ = checkpoint209 := check209

end A326169Proof

-- Audited module AntBlock210
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint210 : Colony × Nat × Bool :=
  (packedColony (fromWords 400 0x12445011f440020c30024c20121c1011dc10121400125bf011fbf00263e0123bd00233d011e3d0123bb01203b0020ba0025b90023380024360020350164c600e2c401654000debe00dfbd0162be00e5bb00e2bb01603d01643b01613b00e3b701a34501244401a5c0001f3d0125bb00213901a3b90126b80022c30020c10063c40161c600e2c00160c400dfbe00e03d00e53c00e23c01e23d00e4ba015dbe00e2b90064390162ba00e0b500dfb400244601a3c4011ec300a13e012740019f4001253d019dbc0022b900a33a0120bb00214101614400e53f01debc00e53701e43b0061b90062b70025c300a0410023bf001e41011f4200253b011fba01a53b01253f00e0c201df3f00e63c0065ba0160bc01e43a01e23a0162bb0163ba005fb700df3600a3440126c300a0c200253800a43d0025b500a33601a0b70061460162c401e3c101dbc301e63b0164bf00663f015e3c01613d00e3b80162bc01e3b900623b01623901e1b800a24601a446011fc40025b7009fbd019f3d00a13900243b01e1c601604601e2bf00e6bc0160bf01e53a01e3ba01e1bc01643a01e2380060b801a3c80025be0022bb01a13801a03900213d0164c800ddbe01e4bd0061bc005eba00e1b900e0b401623a0024c501a340001ec201a1bf00a5c101a1c00021be01604201e1bf015ec400e3bc00623c0161c001df3e01e0be0066bd00e13b005f3901633e00613a00e3c00060c000a2c601a23e019d4301204600213f00a4420122bc0123b90124c100233e005cc000e33b01e63d00e539005ebe005f400163bc00e0bb009bc10125410125bc0023b800a13c00a2bd0062430166c401e44101e3400161c300e2ba0162bf00614101e33e00e4b900dd3d01234800a03c0124bf01a0bb00254001243500624201ddc00164c30162c1015f3d00a3c101a4c600a2bf01a1c30020be00263f00a3b800243700a53d00a2bb01624601e43d01e4c000e1c001e23700e0b901e1be01664101e23b01613f01e13e005fba00214500a4c00021bf0120bd0122c001a33c0122c200e2c201e4c600613e01e43f0060bd01e33901e3bf0164370124c701a1c600a4410022b701e24201e3be01e437015fbd00254601a0bf00a3bc01243901a2c0001f3e005eca00e03e0065c601de3c01e34100623800a2bc00a1c400224000a3c3019dbf00e1bd01e4bb01a444002044011fc701a638012241016443005c3d0161bf00e23901224200a0be01a54001213e0161bd00653e0063bf01a1bb01a44000223d00a4c101a03e0064be0061bb00e23f01debd00e5b500e03c0124c001a03d001fb700a2b901233f009fb500a43801634100633f01e5bd0021bc019ebb01a3c2002441019ec501634000df3800e13800a03f0023ba019d3a01263901df3c019f420021bd01a03400e13d00e1ba01debf01623e00e5380064bd01a43f0120b50120c00124bb01a23b01a03701a03a0061c2011dbf00e4380062c200233b00a4bd00234100dcc00063c00122390124400021b600de4401e13a00e2be00643e01a0b801663601e4bc01214600a04000243c0161ba00e038009e3c00a341019f3c0122be01e43e00254201623f0165c101234201214a011fbe009bc00062c30161450024b600e143001fc2001e3e00e545015ec900df4301e2bd0026410020bf019bbf) (fromWords 207 0x1ec90024480024c60023460022c60020c60025c50024c50023c5001f45002244001bc40026c30026430024430022430021430020c3001ec3001dc30024c20024420022c2002142001fc20026410025410024c10023410022c10020410026400025c00024c00022c00022400020c0001fc0001ec0001c4000253f00243f0023bf00233f00213f00203f001e3f001dbf001d3f001c3f00263e00253e0024be00233e00223e001ebe001dbe001d3e0025bd00253d0024bd00233d0022bd00223d00203d001f3d001ebd00253c0024bc0023bc00233c00223c00213c0020bc00203c0025bb00233b0022bb00213b0020bb001e3b00243a0023ba00233a00213a0020ba001f3a0025b90024390023390022b90022390021b90020b9002039001f390026b80025380024b80023380022380025370023b7001f370025b60024360021360020b6001fb60026350025350023b50020b5002035001fb50020c9001f480022c7002247002446002345001fc50021c4001ec4001c440025420020c2001dc2001f41001d410026bf00263f00273c001dbb0025ba0024b90020b80026b70026370024b70022b7001fb70020360025b5002135002034001e480023c7002047002146001ec50025c40023440022c4001e44002642001d42001bc2001cbe001dbc00273b0020380023370021b70024b6002134001fb40024c8002048001dc8002044001d43001bc3001cc2001c3d001eba0025b70022b50024c9001dc90020c8001fc80023470021c6001cc4001ebb0026ba002235002549002349001fc9002645001d440023c9001bbc0020460025c3001bbd001e3a001cbb001c3b001fc7002148001d3c0021490021c900214a) (fromWords 140 0x65460064c600644600624600614600614500a3c40062c40061440064430063c300e2c301a24301a4420063c20163420462c20462420066410065c100a5410164c101644101a3c102a3410322c103e2410060410065c000e54001e4c00224400223c001a34002a2c002a2400521c002e0c0026040005f4000a53f01e4bf02243f02a3bf02a33f02a2bf03e23f03a1bf02e13f0920bf05a03f009f3f00a5be00a53e0124be01e43e02a3be04a33e0422be03623e0521be06213e0560be02e03e009fbe009f3e005ebe005dbe0125bd02a53d02a4bd00e43d0422bd04223d0321bd02e13d0460bd02603d005fbd005f3d005ebd00653c00e4bc01a43c0363bc03a33c02a2bc03a23c04e1bc03613c01e0bc00603c005e3c0065bb00653b0064bb01e43b02633b0222bb02e23b04e1bb02a13b00a0bb00a4ba00e43a0263ba02a33a0262ba01a23a0261ba01e13a005fba0065390124390163b90123390222b902223901e1b901a13900a0b90064380063b800e2380161b80161380060b80064370063b70060b70060b500a4c202a1c100a1400065bf01e3bd03a33d0123bb0060ba006338), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check210 :
    auditBlock 209 1 checkpoint209 = checkpoint210 := by
  decide +kernel

theorem audit_at210 : audit 210 = checkpoint210 := by
  calc
    audit 210 = auditBlock 209 1 (audit 209) := (block_eq 209 1).symm
    _ = auditBlock 209 1 checkpoint209 := congrArg (auditBlock 209 1) audit_at209
    _ = checkpoint210 := check210

end A326169Proof

-- Audited module AntBlock211
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint211 : Colony × Nat × Bool :=
  (packedColony (fromWords 420 0x124c60023c4002144012641002241012041001f40011ebe011ebd001e3c0125bb00243b001fba0025390123390120b80020b70120b50021c1012338016446015f4500e0c200e4c10161c2015dc20161410165c0015fc000e63d0163be00e33c015e3e0163bc01603c00e0b900e5b800e33700e43500e03401254600a24401a4c0009e3e00203d01a23e00a53b00a23b0120bd01a3bb0121bb00a3370163460164450165c100df3c01e5ba00613a01e3b801e6b70062c40060c200a34401224600a24001a04400203e009fbd00a4bc00a1bc01a1bd00253a011e3e00a2390024b901a23a00a035009f3400e44501e3c301dec200e13d01674101df3f01e53c015dbd00e2b800633b01e0ba00614201a0c400a4bf011f3c00a4b70124bb00223900233700e5c200604200e3be005e42015f4300653c015fbb01e53a01e53e00a042011fbf0026bc00263a01213c01a3ba0122ba01233b01243a002037001fb600634501e6c20060c300e53700e43c00e5b400e33501e0b60021c6012344012441019b430126bb01a43f0026bf019dbc01a0bd00243801a23c01243900a1bb0122b901223800e245016447015fc500e5b600dfbc015f3e00e13800643c01a1460120c601233f00273c01a03f0125ba01a33a01223c0124ba01a1b800213801e3c70065bf00e2ba01e13701603a00613e012548009d3e01a43d00a13c001f3a00a13900213401a1ba00e4c401e33f005ec301e1be00e5c001e1bf0061bf019fc201223f011f4400a33c0022bc01a140011fbe01213e00a63d00a0bb001fb90123be0021ba0024400021400062c701623f015d4401e04500e13e0064430162bd0163ba01e4c000e33d009c4000a2bb0126bd0025b9001f3e009ec001243c00a03b00dbc001e5400165bd0063b900613d0062be0022c301a6440124c10123c001a14300233a01a23f00a0c101a2be00a439001dbd01634900603d0164c00160bc00654101643600a1c2011e4001a443012341011fbd00e3c00164c700e2be01e1c20060bf00e63e00e3b700643800653e0062bc01a1c60124bd01a4400022400122b700a03901223e0126c10122bb0121bf0121be009f3a0061460064c10061c00160be01e2bf01633d01e2c100a24201a44600a0be01a3bf00a03d01a2b901a33f01a3b70164c80161c700e44000e2b60122c201243e0124b7019f3d00654701e0be0063bd01e4380162c1005f3f009e4a0020be00a546011ebc01a2c10022b800e2bb0061c500e23f00e3c2015dc000223d01253b01e44300e04301dfc601e6370162420124c3001cbd01a13f00a1b901624300e0bd01e53f01613f01a13d0025be00243f01e1ba01e43f00e23c0064c201e03d00253e00a13b0022bf019e3d00a535009fbc01e4bf01603e00dfb60062ba01e33e005fb600e4370123c10023bf01a53d0061bd015ebc01e3c1006442015ec601a2c0001fb80021b800604000e3b901dd3901663a011fbc01df410061be0160350021bd00223a011f3f0122be00a4b800253d01644001e0b401e0bf0164bc01e23a01e03601e03900a14201ddbe0024b800234200e33a0064be00e340001d4000a34001e2380164410061b7009dc401a0ba00233e00a3be0160b901a5b601a43c01e14500e03f00643d01a13a009fb800de3b00634201df3b0162bf0124be00e54101a1bf01a54101634301e149015fbf00dbbf00a24301a0c500e4b500a0c300dfc1005e3f0025c5011f49001fc301a23d00e6400060c001dbbe) (fromWords 213 0x1eca0023c80023480024c70025c60025460022460025450024450021450026c40024440023c40021440020c4001fc4001f440024c30023c30022c30021c3001f430023c20023420022420021c2002042001f42001ec20025c10024410023c10022410021c10021410020c1001e41001dc1001bc10027400025400024400023c00023400021c0002140002040001f40001dc0001cc0001bc00025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001ebf001bbf0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001e3e0026bd00263d00243d0023bd0021bd00213d0020bd001fbd001e3d001d3d0026bc00263c0025bc00243c0022bc0021bc001f3c001ebc001e3c00263b00253b0024bb00243b0023bb00223b0021bb00203b00253a0024ba0022ba00223a0021ba00203a001fba001d3a0026390025390023b90021390026380024380023b80021b8002138001f380024370022370020b70020370026360023360021b6001f360024350020b40024480023460020c60025c50023c5001f45002244001bc4002643001dc3002142002640001fc0001ec0001c40001e3f001d3f001c3f001d3e001e3b001f3a0024b8001f370025b60021360020b6001fb60026350025350023b50020c9001f480022c7002247001fc5001c44001dc2001f41001d410026bf00273c001dbb0026b70026370024b7002036002135001e480023c70020470025c4002642001d42001bc2001cbe00273b0023370021b7002134002048001dc8001cc20022b50024c9001dc90020c8001fc8002347001cc40026ba002235002549002349001fc9002645001d440023c9001bbc001bbd001e3a001cbb001c3b002148001d3c0021490021c9) (fromWords 139 0xa5460064460062460061c600a1460064450061450063440062c400a4430063c300e2c301e24300a4c201a4420063c20163420462c204a2420061c20065c100e54101a4c101644101a3c102a3410322c100a5c000e54001e4c002a4400263c001a34002a2c002a2400521c000e14002e0c00260400065bf00a53f0224bf02643f02e3bf02a33f02e2bf04223f03e1bf02e13f0960bf05e03f00df3f00a5be00e53e0164be01e43e0323be04e33e04a2be03623e0561be06613e05e0be03203e009fbe00df3e005e3e005dbe0125bd02e53d02a4bd01243d01e3bd03e33d0422bd04623d0361bd03213d04a0bd02a03d009fbd005f3d005dbd00a53c0124bc02243c0363bc03a33c02a2bc03e23c04e1bc03a13c01e0bc00603c005fbc005f3c00a53b0064bb0123bb02a33b0262bb02e23b0521bb02a13b00a0bb00663a00653a00a4ba00e43a0263ba02e33a02a2ba01e23a02a1ba02213a0060ba0164390163b90222b902223901e1b901a13900e0b900603900a4380063b800e23801a1b80161380064b700643700a3b70065b60060350063c403a24101a43b00e3390261c1), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check211 :
    auditBlock 210 1 checkpoint210 = checkpoint211 := by
  decide +kernel

theorem audit_at211 : audit 211 = checkpoint211 := by
  calc
    audit 211 = auditBlock 210 1 (audit 210) := (block_eq 210 1).symm
    _ = auditBlock 210 1 checkpoint210 := congrArg (auditBlock 210 1) audit_at210
    _ = checkpoint211 := check211

end A326169Proof

-- Audited module AntBlock212
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint212 : Colony × Nat × Bool :=
  (packedColony (fromWords 441 0x125460024460122460021c60021460023440022c40024430123c10022c101214000233d001dbd00213c01253b0123bb0020bb0121380125b60020350123c40164c700e3c300e14301664200e24001604200df3f015ebf015ebe00de3b0165bc00e43a00dfb900e53801633a0160b900e0b60160b600e1c001633901a3c6011fc5002142002541012242011e420121c101a54001204000a5bd01243e0023bc011ebe01a33c019fbc00213900263800a2b700a3b50020b401e54500624501e4bf005e3f00603e01e23d00653c00623c01e0bc0163bc01e1ba0063380123c60124c5012641009ebc01263a00a0ba01a33801a63700a24400a04200e34301e24500e23f01e04300e03d005fbe00e4bb0061bd0161be00e53901de3d00e2380064ba01623b00e03400df3300a3c501a343019e4200a0bd01a6c1019ebf0125bc019d3d00233800a2bb01213a0021c20160c50064c001df3b0064b801e4ba00623a00e3360026420020c200a33e009dc2011fc300a4bc019f3b01a4ba0125be00604301dfbe00e6bb00663b01613d01e3b901e2b901633c01643b00e03600dfb500a2c501274200a0430025b700a3bc0026340023b501a0360061c701634501e44001db420166bc01e43e00e6be01ddbb0160be00e43701e23b01643a0061bc0162ba0162390022c501a3c701204500a53600203c011fbe00a0b80024bc01e14501e0c501634000e73b01e03e0165bb01e33901623d01e4b90161b900e13701a34700263f00a23a0121b70120ba0021be016549005d3f01643e00e13b00df3900613a00e1330161bb0025440123bf009e4301a13e00264001a13f00223f01dfc101e23e01df4300e33b00e2bb01614101dfbd01e13d00663e00e0ba005fba01e3bd00e1b900e43f00e13f0023470122bf011dc40120c500a0be00a3c301a23d01a33a0125400023bd005c4100e2ba01e6bc0065ba00df3d005ec101e43b00603c009b4001a4c001a53d0024390021bd00233e00e2c201e6430164c201e3bf01e14200633b0162400060c20162bf00e438005dbe0123c9009fbd01a44001a03c00a4c101a3b60061c3015e4101e44201634201dfbc00a34001254700a23e01a14200213f0026be0024370024b800a4be00233c01e1c50164be0164410062410162b800e03801623f0166c20162bc01e1be01e1bd005f3b00a0c600a44100224001213e01a23f01a2bd01234100624301e4450060bf01e3be00e03c01e2b801e33e01e3b601a44801a14700a3c00023360162c301e43d01e4b601df3c00a4c701a03e00243d01a3b801a241001fbf00de4900e0bd00654701debb01e2c00062b900233b00a14500a1bf00a342011e4000623e01e53a0124c30020c301204601a5b70122c201e4c2005cbe01e13e00e1b801a1c300a03d0125bf01a0bf01613e00e5bd00644001a13a0124bf0022bc00a4420120bd00653f00e13a00e2be015e3e00653600dfbb01a43f0120be009f3600233a0123be00203600a3b701e3c00063c001e53c00223d011f3c01a34100a3c2019e4601e2bf005fb900e1b70020c000a339011db901a5ba015fbd019ec100223e019fb500e1bc00e23901df3e01e2bd0064b900653e0124c001a03401a03f01a43c01a1ba019fb60120b9006143011e3e00e4b700e3410023ba00a43e00a2c0005d410063410122b80124c100223700ddc301e0b900633f0063bf01a0390165b701643d01a0c50020bf0024bd01e13900dfb7009dbb0023c2011fbb01233f0164bf0025c10161c001e54001a2c301a0c901203f009b3f00e24201e0c400253500e0c2002041001ebf00e5c4015f4a005fc401e23c00a5c000a040011c3e) (fromWords 216 0x1e4a001f490025480024c80025470024470021c70024c60024460021c6002146001fc6001ec60023450022450021c50020c50020450026440024c40023440022c4002044001dc40024430023430022430021430020c3002043001fc3001ec3001b430026c20025c20024c20024420022c20020c2001fc2001e420027410026c10026410025410024c10023410022c1002041001fc10025c00024c00022c00022400020c0001e40001d4000253f00243f0023bf00233f00213f00203f00263e00253e0024be00233e00223e001ebe001dbe001bbe0025bd00253d0024bd00233d0022bd00223d00203d001f3d001ebd001dbd001cbd00253c0024bc0023bc00233c00223c00213c0020bc00203c001fbc001dbc0026bb0025bb00233b0022bb00213b0020bb001fbb001f3b00263a0025ba00243a0023ba00233a00213a0020ba0025b90024b90024390023390022b90022390021b90020b9002039001fb9001d390025b80023380022b80022380020b8001fb80025370023b70022b70021370024360022b60024b50023350020b50020350025b4002034001f34001eca0023c80023480025c60025450026c4002444001fc40021c3001f42001e41001dc1001bc1002740001cc0001ebf001d3d00263c0025bc00263b001d3a002639002638001f380022370026360023360021b6001f360024480023c5001bc4002643001dc3001d3f001c3f001f370021360026350023b50020c9001f48002247001c44001d41001dbb002135001e480020470025c4002642001d42001bc2001cbe00273b002048001dc8001cc20022b50024c9001dc90020c8001fc8002347001cc40026ba002235002549001fc90026450023c9001bbc001bbd001e3a001cbb001c3b002148001d3c0021c9) (fromWords 154 0x65470064c700634700644500624500a1450063c300634300e2c301e2430061c300604300664200a4c201e4420063c201a34204a2c204e2420061c20061420060420065c100e54101e4c101a44103234103e2410261c1005ec100a5c000e5400224c002e44002a3c001e34002e2c002e2400561c002e0c002a0400065bf00a53f0224bf02a43f0323bf02e33f02e2bf04a23f03e1bf03213f09a0bf05e03f00df3f005ebf00a5be00e53e01a4be02243e0323be05233e04a2be03a23e05a1be06613e0620be03603e00dfbe00df3e005e3e005dbe0125bd02e53d02a4bd01643d0223bd0422bd04a23d03a1bd03213d04e0bd02a03d00dfbd005f3d00e53c0124bc02243c03a3bc03e33c02e2bc04223c04e1bc01e0bc00a03c005fbc005f3c0064bb01a43b02a33b0262bb02e23b0521bb02a13b005fbb005f3b005dbb00663a0065ba00653a00e4ba01243a0263ba03233a02e2ba01e23a02a1ba02a13a00a0ba0064b90164390163b90123390262b90262390221b901e13900e0b900603900a4380063b800633800e23801a1b80065b70064b700643700a3b70061b70060b6006036005fb50060340065460061460064430163c102e2c100a14003a33d03613c00653b00e3bb0060bb012138), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check212 :
    auditBlock 211 1 checkpoint211 = checkpoint212 := by
  decide +kernel

theorem audit_at212 : audit 212 = checkpoint212 := by
  calc
    audit 212 = auditBlock 211 1 (audit 211) := (block_eq 211 1).symm
    _ = auditBlock 211 1 checkpoint211 := congrArg (auditBlock 211 1) audit_at211
    _ = checkpoint212 := check212

end A326169Proof

-- Audited module AntBlock213
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint213 : Colony × Nat × Bool :=
  (packedColony (fromWords 455 0x24c7012347012245012043012642002441002241011ebf0125bd011dbb0022ba0024370021b700213801654700e44501624700e1c500e14500e34300e2c300e4420163c200e2c001614100e33c00ddbc00e13b01653c0163bc00e0ba0161390165b700e0340163c501a44700244300a0c30126c200a1c0019fc2001fbf011f3f011f3e001ebb01263c00a3ba009f390025b80123ba01213900213601a0360022400123b901e3c5015fc600614300e54001624301de410161c201e53f0160410065be01643f00e3bb01debd01633d015fbd00613a00e6370062b80063b60060b501a4c50022c501253f009dbf009fbe01a1bd0025bc0022bc01a03c01243c01223a0023b80163c70164c601e64000debb01e6390060bb01633901e63600e24300e04100a2c301a1c50022bf019fc3009fbd009f3e00253b00a13d01a13e0025b9011ebd00a1b800a43a01a1bb009fb4001fb30063c6016344015e4300e0bc0166c2015ec001e5bb015d3e00e3370062bc01e1390061c3012145002540019ebb00a43801253a00a1ba00a2b600e64100e0c100633f00ddc101dfc20064bd015f3c01e4b90165bf0020c301203e00a63b0026bb01a0bd01243901a2390123bc01a3bb0020b600203500e2c40167430060440065b80063bd00663500e3b401e0350022470123c50124c0011bc201a63c0124be00273e019d3b01a03e0024b70122bb0124ba00a13c01a23a0122b90062c601e3c601e04400e53500e03b015fbf0060b900e4bb0121c501a04501a2c000a6bb0120be01263b01a2b90122bd01a43901223900a0b701634800664000e2390161b801e0b90061bf0125c9001dbf01a3be00a0bb001fb90021ba0021b301a13b00654501e3be00de4201e13d006641016140006240019f4101a1be011fc300a2bb00a23b01a0c101203d0121bd0026be00a03a009f3a01243d00a13900a3bf00a0bf00e3460162c001ddc301e0c400e0bd00e3c201623e01633b0165410063be009bc100233a01273c00263a009ebd009e410124bb0020bc00db3f0164c101653e00e4380061be00e33d00a24201a5c301254201a33f0121c20023bb0122c000214201a23f0024b8001e3e01e3c800dfbc01e43f01603d0064c201e3b5002243011ec101a3c201a2c2019f3c00e33f01e54600623f01e14100e13e0066bf0064380064b90064bf00e33b01a14501253e01a3c100a1c10123380020b801a1bf01274201a23c01223e01223d001fbb00e0c500e44000e23f01613f01e23e0162be01e3400022c30124c500a03f01243e009fbc01a23801a2be01243601644901e14600e3bf00e33501a2430124bd012536011fbc00e4c601e03d00643e01e3b701e240005fc0001ec900213d0025c7011f3b01a24000233900e33a00e14400e1be00e34101de3f0022be0125ba0164c400e0c201604701e5b601e2c101a442001d3e0121be0022380161c400603e0165c001e0be01a0be00a53d00a3c001613b0164c00062bd0064430160be0025bf00a0ba00233e019dbe00a4b6009f3b0164400160bf005f3700e3390163bf0060370063b801244000a34001a4bc00e23c015f3d01634200e3c101de4501233f00203900223700e0bf00633a015dba0165bb019f3d01dec000e23d01dfb400223c00a1b9011fbe01a23d0025390025be01e4bf01603501604001e43b01e1b901dfb501e0b80021c3015e3f00253700a2c100e3b900e43d0062c1001dc10023c101e2b701e4c000e236009d4301a0390023bf00243f01603a01a53701a3bd0160c60060c000e4bc0121b9002037005dbc0063c301dfba01e33e01a43f0065c201a1400125c001e2c20160ca01e03e00db3e0022c201214400653600a04200e04000debe00a544019eca00204401a1bc0065c100e03f015c3f) (fromWords 217 0x1f4a001e490024c70023c70021470025460023c60022460020c6002046001e460024c50024450022c5002145001fc50025440023c40022440020c40024c30023c30022c3001f43001e430027420023c20023420022420021c2002142002042001dc2001b420025c10024410023c10022410021c1002141001ec1001c410026400025400024400023c00023400021c0002140002040001b4000263f0025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001e3f001b3f0026be0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001e3e001c3e00243d0023bd0021bd00213d0020bd001fbd001e3d0026bc00243c0022bc0021bc001f3c001ebc00253b0024bb00243b0023bb00223b0021bb001ebb001e3b00253a0024ba0022ba00223a0021ba001fba0025390023b9002139001f39001db90025380024b80024380023b80021b80021380020380026370025b70024b70024370021b7001fb70025b60025360024b60023b60020b6002036001fb6002535001fb50026340020b4002133001f33001e4a001f490025480024c80024470024c6001fc6001ec60026440024c4002044001ec3001b430025c2001fc2002741001d40001bbe001ebd001cbd001dbc0025b9001d390025b8001fb80025370024360022b60024b50023350020b50025b4001f34001eca0023c80023480025c60026c4002444001f42001dc1001bc1002740001cc000263c001d3a002639001f380026360021b6001bc4001c3f001f37002136002635001f48002247001c44002135001e48002047001d42001bc2002048001dc8001cc20022b50024c9001dc90020c8001fc8001cc40026ba002235001fc9002645001bbc001bbd001e3a001cbb001c3b002148001d3c0021c9) (fromWords 166 0x65470062470065460064c60063c60061460064450061c500e1450061440060440064430063c300634300e2c30262430061c300a4c202244200a3c201a34204e2c204e2420061c20061420060420065c100e54101e4c101a3c10323410322c10261c10060c1006041005ec1005e4100664000a5c000e5400224c003244002a3c00223400322c00362400561c000a14002e0c002e04000a5bf00a53f0264bf02e43f0363bf03633f02e2bf04e23f0421bf03213f09e0bf05e03f005fbf00df3f00a5be00e53e01a4be02643e0363be05633e04e2be03a23e0621be06a13e0620be03a03e011fbe011f3e005e3e005dbe005d3e02e53d02e4bd01a43d0263bd03e33d0462bd04e23d03a1bd03613d0520bd02a03d011fbd005f3d005ebd00e53c0164bc02243c03a3bc03e33c02e2bc04623c04e1bc03613c01e0bc00a03c009fbc005f3c00663b00653b00a4bb01a43b0123bb02e33b02a2bb02e23b0521bb02e13b0060bb005fbb009f3b005ebb00663a0065ba00653a00e4ba01243a02a3ba03233a01e23a02a1ba02a13a00a0ba00603a00a4b901643901a3b90163390262b902a2390261b90221390120b900a03900a4380063b800633801223801e1b80060b80065b70065370064b700a3b70065360060b6006036006035005fb5006034005fb401644103a24100e5bd02a2ba00e138), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check213 :
    auditBlock 212 1 checkpoint212 = checkpoint213 := by
  decide +kernel

theorem audit_at213 : audit 213 = checkpoint213 := by
  calc
    audit 213 = auditBlock 212 1 (audit 212) := (block_eq 212 1).symm
    _ = auditBlock 212 1 checkpoint212 := congrArg (auditBlock 212 1) audit_at212
    _ = checkpoint213 := check213

end A326169Proof

-- Audited module AntBlock214
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint214 : Colony × Nat × Bool :=
  (packedColony (fromWords 480 0x25470122470021c5002343012042002541002041001e4101264001214000253e011e3e001d3e00253d0024bd00233d01213d0020bc001f3b011ebb0025ba0023380020b801253700203500e4c601634801624601604401664300e44000e240015ec00165be015dbc00e2b900e43600e1b600e13701a4c700a3c50122c700224500a0c50023c300a2430024c20124420023400121c10023bc009d3c0021bb01a4bc01a33c00213a0121b90126370020b401a34501644800644400e0c20166c30061c1015fc300dfbe01df3e01df3d00deba01e63b00e3b9005f3a00e5b70163bb01e13800e13501603700624101e3b801244501204600a0c300a4c001a1c3011ec10122420125bf019fc100263e01a3bf00a33b019e3d01a2bd01203d00a0ba00a5b700a2380024360021350164c600e2c401654000ddbe005fbf0161be0065bd00e2bb01e03b01e43b01e23900e3b701244701254601a5c0009e3b01a5b900a03b01a2b901a5b60022c30020c10062c401e1c400e2be01dfc2005fbe005f3f00e53a00613e01613f00e5b801debc0061b900e4390161bc00dfb3005fb400244601a2c4011ec300213c01a642019e4001263b019cbe0023b700233c01a0b900a14301e14400e53f015ebc00643901e5390061bb0062b70026c100214100a2bf009d41019f4200a43d011fbc01253901263f0060c401e03d00e63a0066bc0160be01643a01e2380163bd0163bc00e0b500603600234401a6c30020c400263800243d0026b50024340120b500e2460163c60164c101dbc101663d0164bf00673f01dd3a01603f00e4b60162bc01e4b900e13b01623b0162ba00a24601a346019fc400a4b50020bb01203f00a03900a43b0161c601e04401e2bf00e6ba01e0bd01663c01e2b80162be01e43801623a00e0b60123c80026c00022b901223801213900223f0165ca005dc00163bf00e0ba005fba00e1b90061b401e13a00a4c501a33e001ec201a0bd00a5c10121c000a1c001df400161bf015fc400e2ba00623c01e0c001603e01e1bc00e6bd00e03900df3901e43c00613a00e3be0060c00023c601a240011e4301a04400a03d00a34201a1be01a2bb01a4c100243e005bc200633b01673d00663b005ebe00de4001e4ba0060bd009abf01a44101a4be00a3b800223e0023bd00624301e5c201654301e33e01e1c100e3ba0162c100e14101624000e4b700de3d01a34800203c0124bf019fbd00a44201243500624401dec00163c301e2c1015f3d0023bf01a4c60022bf01a0c100a0be00a63f0024b800a43900253f0023bb01614601653f0163c20061c20163390060b90161c001e74101e23b01623f01623e005fbc00214500a3c000a1bf01a0bf0122be01233e01a2c000e2c201e4c400e03e01e43d00dfbb01e2370162bf01e43501a3c90121c600243f00a2b501e2420164be01e535015fbd00a4460120bd0024be0124370122c0009f40005eca00e13c0065c8015f3c01e23f00633a0023ba0021c400a13e0023c1019dbf00e2bd0165bb0125440021420120c701a53601234101e441005d3f01e1bd00623901a1440020be01a54001a03e0160bf00e53c0063c101a0bb01a44000a23d00a3c301213e00e5be00e0b900633f01ddbd0064b700df3a0124c001213f001fb70023b901a33f009fb700243801e43f00634101e4bb0022bc019ebd0123c200a341011ec501634000603a00623800a03f00a2ba019d3a01a53b01df3c011f400022bd01203400623d00e1b801dfbd01e23c00e53800e5bd01a43f019fb50120c001a3bb012239019f350121380061c4011ebf00e53600e2c000a33900a3bd00a24100ddc000e3c00123370125400022b600dd4201e0380063c0006440019fba0165380163be01214600a04000253c0161ba006038001e3c002443019f3a0123be01e43e0026420161410165c101234201a04a019fbe001bbe0062c30161450025b6006043009fc0001f3e006545015ecb00e0430161bd0026410020bf011cbf) (fromWords 226 0x20ca0025c9002449001ec90025c70025470023470023460022c60021460025450023c50022450021c50020c5002045001e450023440022c40021c40021440027430025c30024430023430022430021c30021430020c3002043001fc3001dc3001d430026c20026420025420024c20024420022c20020c2001e420026410025410024c10023410022c10020c1002041001f41001e410025c00024c00022c00022400020c0001fc0001ec00026bf00253f00243f0023bf00233f00213f00203f001ebf001dbf00273e00253e0024be00233e00223e001ebe001dbe001d3e001b3e0025bd00253d0024bd00233d0022bd00223d00203d001f3d00273c0025bc00253c0024bc0023bc00233c00223c00213c0020bc00203c001fbc0026bb00263b0025bb00233b0022bb00213b0020bb00203b001fbb001f3b001dbb001d3b00263a0025ba00243a0023ba00233a00213a0020ba00203a001f3a001dba0024b90024390023390022b90022390021b90020b9002039001fb90023380022b80022380020b80023b70023370022b70022370020b70020370022360023b50020350023b4002034001fb40021b3001fb3001f4a001e49002147002246002046001e46001fc50023c40022440024c3001f43001dc2001b42001c41001b4000263f001c3e001e3d0026bc001ebc001e3b001db9002538002038001fb7001fb60026340020b4002133001f33001e4a001f490025480024c8001ec6002644001ec3001b43002741001d40001bbe001cbd001d39001fb80024b50025b4001f340025c60026c4002444001f42002740001cc0001d3a001f380021b6001bc4001f48001c44002135001e48001d42002048001dc8001cc20022b50024c9001dc90020c8001fc8001cc40026ba002235001fc9002645001bbc001bbd001e3a001cbb001c3b002148001d3c0021c9) (fromWords 166 0x654600a4c600a3c60062460061460064450121450062c40061c400614400604400644300a3c300e2c30262430061c300664200a4c202644200a3c201e34204e2c204e2420061c200614200a5c101e4c101644101a3c10363410322c103a24102a1c100614100a0c1005ec100a5c000e5400264c003644002a3c00263400362c003a24005a1c00320c002e040005f40005e4000663f00a5bf00e53f0264bf03243f03a3bf03a33f0362bf05223f0461bf03213f0a20bf06203f005fbf00df3f00e5be01e4be02a43e03a3be05633e0522be03e23e0621be06e13e0660be03e03e015fbe015f3e005dbe00e5bd01e43d02a3bd04a2bd04e23d03a1bd0560bd02e03d011fbd005f3d005ebd005e3d00e53c0164bc02243c03e3bc04233c0322bc04a23c04e1bc03613c00a03c00dfbc005f3c00a63b00653b00a4bb01e43b0163bb02e33b02e2bb02e23b0521bb02e13b00a0bb00603b005fbb00663a00653a00e4ba01243a02a3ba03233a02e2ba01e23a02a1ba02e13a00a0ba00603a005fba005f3a00a4b901643901a3b901a33902a2b902e23902a1b90221390160b900a03900653800e43800a3b801a23801e1b800e1380060380065b70064b700a3b70065b600a5360060b60060360060b5005fb5006034005fb400a54100614000a53e02a53d02a4bd03a33d03213d01a0bc005f3b), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check214 :
    auditBlock 213 1 checkpoint213 = checkpoint214 := by
  decide +kernel

theorem audit_at214 : audit 214 = checkpoint214 := by
  calc
    audit 214 = auditBlock 213 1 (audit 213) := (block_eq 213 1).symm
    _ = auditBlock 213 1 checkpoint213 := congrArg (auditBlock 213 1) audit_at213
    _ = checkpoint214 := check214

end A326169Proof

-- Audited module AntBlock215
namespace A326169Proof

open OMA.S_oeis_a326169

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def checkpoint215 : Colony × Nat × Bool :=
  (packedColony (fromWords 496 0x12246001ec1001fbf0025be011dbe00243d0023bd00243b0123390120b90023b80021380120380024b7002036001fb500e54601624800e1c400e34201604300e54000e04000de4001664101614100e53d015e3f00dd3d00e53c00e4bc00e33c01613e00e0bb00df3a015ebc00e5b900e33700e0b701653800e03400254601a2c80122c6019fc401a5c30024c000a1c0011f4001a53e019d3c00a2390024b600a1360021b701e4c60063c60162c800e2440060c60063c400624400e4c101e4410063410161c200e3bb005d3d0061bc0164bd01633d00e13901e1b801663800e0b301e34401a3c80024c400a04201a64300a14101204300203e011fbe019ebd001f3a01a5bb002439001fba00263701a33b0121b800a0b50120b700a1c101243801644601e0450060c40064c10161c4015ec20162430165c001dfc000663f0163c000633c015e3e0162be01e03c0060bb00e5b600623900643700e13401a44600a24401a4c0009d3e009f3f01a13e00263d00a23b019fbb0124bb01a1b900a3370164480165470165c1005e3c01e5b800603c0162ba01e5b50062c400e0c000234401a14400233e012042009f3e009ebf0025ba00a0be0121bf002638019e3c00223900a3b901a13c009f330020340064470162c501dec200e13b01664301de3f01e63a01dcbd00e3b600e33b0160ba00614401a0c400a4bf011f3c0024b90125b900a13b0023370066c200614200e2be00dd40015f4300e43c01dfbb01653a01e63e00a044019fbd00a5ba00273c01a03e0124ba01a1b801a33d01243c002135009fb600e34301e6c20060c500663900643e0066b60064350160b600a1c601a346012541011c4101a5bd01a43f00a6bf019cba0120bf00253601a23c01a43900a0bb01a1bb01a23a00624701634701dfc30064b600e0ba01e03e00603a00e43a01a1460120c401233f00a63a01213d01a5bc01a23801a23e0124b801a1ba0021360163c90066c100e2b801e23701613a00624001a54a009d4001243f00a03a009f3a00a13900a13401a0ba00e4c401633f005ec301e0bc00e5c00161c100e1bf011fc001a13f019f4400233a0022bc01a040019fbe01223c00273d009fb9001fb90124bc0021ba00243e0021400063c7016241015e4401e04300603e00e34101e1bd0162bc0164c200643f009b420023bb01a6bd0026bb001f3e001ec001253a00a03d00dabe01e4400164bf00e3b700e23d0063be0022c301264201a4c301a2be01224100a33a0123410021c10122c0002537009dbd01e34700e03b0164c001dfbc0064430164360022c4019e4001a34301a241011fbd00e3be01e4c50062c00160c200e0bd0066400064b900643a00e53e0063bc0121c60125bf01a34200a1420123b900213901a14001a6c10122bb01a1bf0122be00203c00614600e3bf00e1be01e0be0162bf01e33d0162c100a2420125440020be0124bd009f3b01a1b701a23f0124b501e3c80161c700e43e0062b60122c201253e0125b5019f3d00e4450160be00e4bd01643801e2bf00df3f009e4a00a0bc00a548019ebc0122bf0023ba00e3b900e1c300e13d0063c2015dc000a23d01263b0165450061430160c801e53501e3400124c1009cbf01223d0022b90161450060bf01e53f01e03d01a03f00a4bc00a3410160bc01e43f00623e00e3c201613f00263e00a0390023bf011e3d00a437009eba01e4bf01e13e00dfb60063ba016340005fb800643901a3bf0023c101253b0062bd01debc0163c3006342015ec601a2c00020ba0022b800604000e2b9015d3b01e53a011fbc015f4100e2bc01e0330022bd00223801203d01a1bc00a4b800a53d01644001dfb401e0bf01e3ba01e23801df3401613900224401debe0025b600a24000633a00e3bc00e240001e4000244001e3360165410062b7009cc2019fb800a34000a3c001dfb90125b801a33e01e14500e03f00e53b01a13a0020b8005e3d00e442015f3b0163bf0124be00e64101a0c101a54101634301e04901dfbd00dbbd00a24301a0c50065b70020c3005fc1005f3f0025c5019e4b009fc301a13d00e6400060c0015cc0) (fromWords 248 0x1ecb0025ca00204a001eca0023c90025c80024480023c80023480024c70024470022c70022470020c70025460024c60024460023c60021c60024c5002445002345002145001ec50025440024c40020c4002044001fc40026c30026430025430023c30022c3001e430025c20023c20023420022420021c2002142002042001fc2001ec2001bc20026c10025c10024410023c10022410021c1002141001fc1001ec1001d41001bc10026c00026400025400024400023c00023400021c0002140002040001f40001e40001dc000273f0025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001d3f001cbf001abf00263e0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001e3e001cbe00273d0026bd00263d00243d0023bd0021bd00213d0020bd001fbd001ebd001dbd00263c00243c0022bc0021bc001f3c001e3c001dbc00253b0024bb00243b0023bb00223b0021bb001ebb00253a0024ba0022ba00223a0021ba001fba001eba0025b90025390023b9002139001f390026380025b80024b80024380023b80021b80021380026370025b70025370024b70024370021370025b60025360024b60024360022b60020b60020360026b50025350024350020b5001fb5001f350024340021b40020ca0025c9002449001ec90025c70023470022c6002045001e450027430025c3001dc3001d430026c2002542001e42001f410026bf00273e001b3e00273c0025bc0026bb001dbb001d3b001dba001fb90020b70022360023b50023b40021b3001f4a001e49002147001e46001fc50023c40024c3001f43001dc2001b42001c41001b40001c3e001db9001fb6002634002133001f33001e4a001f490025480024c8001ec6002644001b43001d40001cbd001d39001fb80025b4001f340025c60026c4002740001cc0001f38001bc4001f48001c44001e48002048001dc8001cc20024c9001dc90020c8001fc8001cc4002235001fc9002645001bbc001bbd001e3a001cbb001c3b0021480021c9) (fromWords 177 0x654600a4c600a3c60061c600a1460064450121450060c50063440062c400a1c400a1440060c400604400644300a3c300634300e2c302a2430061c3005fc30066c200664200a4c202644200a3c202234204e2c204e2420061c20061420060420066c100664100a5c100a5410224c101644101a3c103a3410322c103a24102e1c100a14100a0c100e5c000e54002a4c003a44002e3c002a34003a2c003a24005a1c000a1400320c0032040005f40009e4000663f00a5bf00e53f02a4bf03643f0423bf03a33f0362bf05223f04a1bf03213f0a60bf06603f00df3f00663e00e53e01e4be02a43e03a3be05a33e0562be04223e0621be06e13e06e0be04603e015fbe015f3e00e5bd02a53d02e4bd03a33d04a2bd05223d03a1bd03613d0560bd03203d011fbd005f3d005ebd009e3d00e53c01a4bc02643c03e3bc04233c0362bc04a23c0521bc03613c01e0bc00e03c00dfbc005f3c005e3c00a63b00a53b00a4bb0163bb03233b02e2bb02e23b0521bb02e13b00a0bb00603b005fbb009f3b00a63a00653a00e4ba01243a02e3ba03233a02e2ba01e23a02e1ba02e13a0120ba00603a005fba005f3a0065b900a4b901a43901e3b902a2b902e23902a1b902613900a039005fb90066380065380064b800e43801e23801e1b8005fb80065b700a3b70061b70060b70065b600a5360060b60060b5006034005fb400a5be01a43d0263bd01a43b0163390120b90063b800a138), 27, true)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem check215 :
    auditBlock 214 1 checkpoint214 = checkpoint215 := by
  decide +kernel

theorem audit_at215 : audit 215 = checkpoint215 := by
  calc
    audit 215 = auditBlock 214 1 (audit 214) := (block_eq 214 1).symm
    _ = auditBlock 214 1 checkpoint214 := congrArg (auditBlock 214 1) audit_at214
    _ = checkpoint215 := check215

end A326169Proof

-- Audited module AntFieldSupport
namespace A326169Proof
open OMA.S_oeis_a326169

theorem colony_eq_fields {s t : Colony}
    (a : s.ants = t.ants) (b : s.black = t.black) (e : s.eggs = t.eggs) : s = t := by
  cases s
  cases t
  simp_all

theorem late_audit_of_mate (t : Nat) (s : Colony) (ht : 156 ≤ t)
    (hm : hasMating s = true) :
    auditNext 156 t (s, 27, true) = (step s, 27, true) := by
  simp only [auditNext, hm, decide_eq_false (Nat.not_lt.mpr ht), Bool.false_and,
    Bool.false_eq_true, if_false, Nat.add_zero, Bool.or_true, Bool.and_true]

theorem mate_of_two (s : Colony) (a b : Ant) (ha : a ∈ s.ants) (hb : b ∈ s.ants)
    (hma : a.male = true) (hmb : b.male = false) (hc : a.cell = b.cell) :
    hasMating s = true := by
  apply List.any_eq_true.mpr
  refine ⟨a, ha, ?_⟩
  simp only [hma, Bool.true_and]
  apply List.any_eq_true.mpr
  exact ⟨b, hb, by simp [hmb, hc]⟩

end A326169Proof

-- Audited module AntData216
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint216 : Colony × Nat × Bool :=
  (packedColony (fromWords 516 0x125460123c60121c60021460023440020c100263f0121bf01263e00253e011ebd0024bc00263b01253b001fbb00263a0121ba0126380120b70120b501624700dec000dfbe00e5bd015dbf00e43c00e3bc00e43a01633a0160ba00e3b700e13701603900e4b600e03500dfb400a4c601a1c800224400a2c2019fc300a4c0009fc0009dc001a5c10121c10025bd019dbf001dbd0025bc00253c0023bc0121be00213b001fba019e3c00a5390023b700a03701a4b80020b400e54501e2c701e2c5015fc50165c40064c10061c101df3f01e53d01dd3b00e23800e4b500e1350061b801a44600244601a2480022c400a04600244400a1c400254101a3c100a2c101224200a33b009cbd00223c01a43d01a2bd00a0b901a1380126b80021330123c40163c900e4c300604301664400614201604400e03d01dfbd015ebe005f3b01e5ba00643a00dfb900e63601e33a01e1b70060b601e0b60061c201e4370124c6019fc500214400a44101a144011f4201a1c301a54001204000a5bf01244000a2bc011ebe01233e0120bc00a03b00a53600a1b90024b70021b401644700e24301e4bf00dd3d005f4001613f00e63c00623c01dfba01e4ba01e1b800e3360124c801a4c7012641001ebc01a538009fbc01233a01263500a24400214000634501e14300633f01e041005f3f00debe0065bb0060bf01e1be00e637015e3d00623a0063ba01e13b005f340060350024c701a245019e420021bb0126c3011ebf0126ba019c3d0024360023bb01a03a00a0c40160c50064c001df3b0064ba01e5b800e13a0063380027420021c200a23e009cc0011fc300a3bc01203b0125ba01a5be006045015fbe00e5b900e73b01603f01e4b90161b901e33c01e43b006136005fb70023c301a64200a04500a5b90024be00a6360024b50121360061c701e34501654201dc4001e5bc01e43e0066c001dcb901e0be00e53501e23b01e43800e0ba0161bc01623b0022c70123c701204300253600213a019fbe009fba0024ba01e14501e0c301634000e63901e13c0165bd01e23701e23d01e4b70161bb0061370124490027410023380122b701a0ba00a1c001e549005d4101644000e03900df3900613a00e13301e0b900a44401a2bf009e4301213c00264001224100a13f015fc101e13e01df4300633b00e2bb016041015fbf01623d00e73c005fba00dfb80164bd00e1b900e43d00e13f00a3470122c1019dc40120c30020be0023c101a13d01233c01a44200a3bf005b4300e3ba0166be00e6ba00df3d005ec101e53900e03c001b3e01a3c001253f0024370022bd00243e00e2c20166430164c40162bf01e24000e33901634200e1c00162c100e536005dbe01a2c70020bb01a44001203c00a3c30124b60062c5015e4101e34201624201dfbc00a33e01a44500a24001a04200a03d0026c000a43900a3ba0025be00a33c01e1c501e5be01634300614301e3b800e1380161410166c20162bc0161c001e2bd00603d00a0c600243f00a13e01a03e01233f0123bd01a24100624301e54300e0bd0164be00df3a01e1b60162400164b601a34801a14700a3be0023360162c301653f0165b601df3c00a3c501213e00253d0124b801a23f009ebf005e4b00e0bb00654901debb01e2be0063bb00a33900224300a0bd002442011e4000e23c01663c01a4c500a0c301214801a4b501a2c00164c2005cc001623e0062ba0121c500213f0125bf0120bd01e03e00e4bb00e34001a03c0124bf00a1be00a34201a0bf00e63d00e0380063c0015e3e006438005ebb01a43f01a0be009f3600a33a0123c000203800a3b901e3be00e3c001e53a00a23d011f3c0124430023c2011f4601e2bf0060bb0062b90020c0002339011dbb01a4ba015fbd011fc100a23c0120b30062be00623901603e0161bd0064b900e53c0124c001203401a03f01243a0122b8019eb40121b9006245011f3e00e5b500e23f00a2ba00243c0022c000de3f00e43f0123b601a4c100a237005cc3015fb90063410063c1019f3901e5b701e33d01a0c50020bf00a4bb01e1390060b9009dbd0024c2019ebb01a33f0164bf0026c101e0c001e54001a2c30120c9019f3d009b3d00e24201e0c40026370060c4002041001fbf0065c601de4a00dfc201613e00a5c000a040011d40) (fromWords 231 0x1e4b00254a0020490022c80022480025470023c70021c70023460022460021460020c60025c50025450022c50020c50023440022c40022440021c4002144001f44001e440024430023430022430021c30021430020c3002043001fc3001ec30026420024c20024420022c20020c20026410025410024c10023410022c10020c10025c00024c00022c00022400020c0001fc0001ec000263f00253f00243f0023bf00233f00213f00203f001ebf001e3f00253e0024be00233e00223e001ebe001dbe001d3e001abe0025bd00253d0024bd00233d0022bd00223d00203d001f3d001e3d001d3d00253c0024bc0023bc00233c00223c00213c0020bc00203c001fbc001ebc001d3c00263b0025bb00233b0022bb00213b0020bb00203b001fbb001f3b00263a0025ba00243a0023ba00233a00213a0020ba00203a001f3a001cba0026390024b90024390023390022b90022390021b90020b90020390025380022b80022380020b80020380023b70023370022b70022370021b70026b60023b60023360021360025b50024b5002135002134002034001fb40020b3002033001ecb0025ca00204a001eca0025c80023480024c70022c70020c7002345001ec50026c3002543001e430025c2001fc2001bc2001d41001bc10026c000273f001d3f001abf001cbe00263c001dbc001ebb002539001f390021370026b5001f350024340021b40020ca0025c9002449001ec90025c7001e45002743001dc3001d43002542001e4200273e001b3e001dbb001dba0022360023b50023b40021b3001f4a001e49002147001e46001fc5001dc2001b40001c3e001db9002634002133001f490024c8002644001b43001d390025b40025c60026c4002740001f38001bc4001f48001c44001e48002048001dc80024c9001dc9001fc8001cc4002235001fc9002645001bbc001e3a001cbb001c3b0021480021c9) (fromWords 193 0x65490064c70062c700e4c60064460064450063450062c50062450121450060c50062c400a1c400e14400a0c400604400644300a3c300634300e2c302a2430061c30061430060c3006043005fc30066c200664200e4c202a44200a3c202634204e2c20522420061c20061420060420066c100664100a5c100a5410264c101644101e3c103a3410362c103a2410321c100a14100604100e5c000e54002e4c003a4400363c002e34003e2c003e24005e1c000a1400360c0036040005f40009e4000e5bf00e53f02a4bf03a43f0423bf03e33f0362bf05623f03613f0aa0bf06603f005fbf011f3f005ebf00e5be0224be02e43e03e3be05e33e05a2be04623e0661be07213e0720be04603e019fbe015f3e005ebe0125bd02e53d02e4bd01e43d0263bd03a33d04e2bd05623d03a1bd03613d05a0bd03203d011fbd009f3d009e3d00663c0065bc00e53c02643c03e3bc04633c03a2bc04a23c0521bc03613c01e0bc01203c011fbc005f3c005e3c00a4bb01a43b0163bb03233b02e2bb02e23b0561bb03213b00a0bb00a03b00df3b005ebb0066ba00653a0164ba01643a02e3ba03633a02e2ba01e23a02e13a0160ba00603a009fba005f3a0065b900653900e4b901a43901e3b901633902a2b902e2390321b90261390160b900e039009fb9005f390065380064b80124380063b801e2380221b800e138005fb80065b70064b700643700a3b70062370061b70065b600a5360064b600613600a0b60064b5006034005fb40063c60061460060c10461bf00a53e0164bc00663b00653b00663a02a1ba), 27, true)

end A326169Proof

-- Audited module AntAnts216
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_216 :
    (step checkpoint215.1).ants = checkpoint216.1.ants := by
  decide +kernel

end A326169Proof

-- Audited module AntBlack216
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_216 :
    (step checkpoint215.1).black = checkpoint216.1.black := by
  decide +kernel

end A326169Proof

-- Audited module AntEggs216
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_216 :
    (step checkpoint215.1).eggs = checkpoint216.1.eggs := by
  decide +kernel

end A326169Proof

-- Audited module AntBlock216
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event215 : hasMating checkpoint215.1 = true := by
  have ha : checkpoint215.1.ants[3]? = some (⟨(-3, 2), 2, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint215.1.ants[119]? = some (⟨(-3, 2), 3, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at216 : audit 216 = checkpoint216 := by
  have hstate : step checkpoint215.1 = checkpoint216.1 :=
    colony_eq_fields check_ants_216 check_black_216 check_eggs_216
  have hcheck : auditBlock 215 1 checkpoint215 = checkpoint216 := by
    calc
      auditBlock 215 1 checkpoint215 = (step checkpoint215.1, 27, true) :=
        late_audit_of_mate 215 checkpoint215.1 (by decide) event215
      _ = checkpoint216 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 216 = auditBlock 215 1 (audit 215) := (block_eq 215 1).symm
    _ = auditBlock 215 1 checkpoint215 := congrArg (auditBlock 215 1) audit_at215
    _ = checkpoint216 := hcheck

end A326169Proof

-- Audited module AntData217
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint217 : Colony × Nat × Bool :=
  (packedColony (fromWords 538 0x25490122c70024460120c50122c40023420026c10021c1001f40011e3d001e3c00243b0026ba0023b90125380025b70123b70122370124b5012034011fb40121460165470163c70161c700e14500e34300e0c000e63e0161c001663f00e53d015ebe00e4bb00e63a01653c00dfba00e6390161bb0166390160b80160b601a1c7009e4000203e00a53d019d3f0024bc00a33c00a3ba0123ba01213a00a33700a0b70120b90025360020b5009f3400e4c501e1c700e2430062c3015fc40064c1005fc100ddbf01e5c00161c200e5bc01ddbe005dbe0065bd00e53b00e3bb0161bf00e13a005fbb01de3b00653a00e3b600e03601e4b70060b500a4c501a24701a24501204501a54400254100a141011fbf01a4bd011dbb00a1b800a43500a0b500a13801e44500644701624900e2c300e0450064450061c500e54001e3c00062c201624300633c00dcbc00e23b01e43c0162be0060ba01e1370166b900e1320163c501a3490025430020c30126c400a0c2019fc4009fbd01203d011f3e001fbb01a53a0024ba0020390026b601a2ba01a13700a03601213600a1420124b70164c7015fc600e14300e440016145015f430161c401e53f01604100e5be01644100e2bb01debd01e33d01e0bb00603c00e5350061ba0064b800e1b301a3c700a1c301253f009cbd009ec00121bf00a5bc0022bc01203a01253a01223800a2b601e4c70164c801e64000debb016539005fbd01e3390166360062450061410023c501a0c30023bf0120c1009ebf009e3e00263b00a03f01223e0026b7011ebd00a1ba00243a01a0bb009eb4009fb500e4c601e244015e430061bc01e6c201debe0166bb01dc3c0064370063bc01603b00e0c3012145002540019ebb00a43a01263800a0ba00a2b80067430061c300623f00dcbf01dfc20063bd01e03a01e5b901e5bd009fc5019f3e0026390027bb0120bf01a43901223901a2bc0124bb0021b6009f370063c401664300e04400e5b800e4bd00e63500e4b401e13500224701a2c50125c2011cc001263c0124be002740011d3901213e0025b50122bb0124b800a03a01a13c01a1bb00e2c601e3c601e04200653700e13901dfbd00dfb90064bb0121c501a04301a2c000a5b901a0bc01263d01a1b701a1bd01253701a13b0021b701e44800674200633901e2b60160bb00e1bf0125c9001dc101a3c0009fb9009eb90021ba00a0b301a03900e44301e2be005e4401e13b006641016242006140019f410121be011fc30023bb00a23b019fc1019f3f0122bd0027bc009f3a00203801253d00a1390024bd00a0bf00e34601e2c001ddc301e0c20060bf0063c201e13c01e33b0164430063c0001bc300a33a01a63e00273a009ebd009e4101a4b9009fbc00db3d01e3bf01e53e00643800e2bc00643f00a24201a5c301a44401a23f01a1c000a2b901a2c20022400123410025b6001e3e0162c800e0ba01e43f01e03b00e3c20164b7002345019dc10123c201a1c2019f3c00633f01e44400624101e04100603e00e6bf00643a0063bb0065bf00633d01224501263e0123c30021c30124380021b801a0c101a64201a23c01a14001a23d0020bd0060c700e43e00e13d01e03d01e33e0163be01e2400022c301a4c300213d01253e009eba0122360122c001a43601634901614800e3bd00e33501a2430125bf01a536011fbc00e3c401613f00e53c0164b901e23e005ec0001ecb00a03b00a4c9019e3b01233e00a33b00633a00e24200e0bc00e441015e4100a1bc0126bc01e4c40060c401e1470164b60162c1012542009c400122be00a23a0161c600e13e0165c00160be0120be00253b0023c001603d0164c000e1bd00e34101e0be0026bd009fb800a340019dbe00a3b8001f3b01644001e0bd00df3500633b0163c100e03700e3b801243e0024400125ba00623e015f3d01e4420063c3015f4701233f00213b00233900e0bf00e33801ddba01e4b9019f3d015fc200623d01e0b200a23e0022b9019fbe01a13d00253900a4bc01e4bf01e03301604001e43901e2b701deb301e1b800a1c5015f3f00a5350022bf00e2b900643d00e2bf009dbf00a3bf01e3b50164c2006238009c43019f390023c100a341015f3a01263701a2bd0160c60060c000e4ba0121b900213900ddbc00e4c1015ebc01634001a43f0066c201a0400125c001e2c20160ca015f3e00db3c0022c201214400663800a044006042005fc0002646011eca009f4201a0be0065c100e03f015d41) (fromWords 247 0x1e4a0025490023c90020c90021c80024470023470022470025460024c60024460023c60021c6002046001f460024c50024450023c50022450021c50021450020450025c40024c40024440023c40020c4002044001dc40026430024c30023c30022c3001f43001cc30027420026c20023c20023420022420021c2002142002042001f420027410026c10025c10024410023c10022410021c1002141002041001fc1001ec1001e410026400025400024400023c00023400021c0002140002040001f40001e40001dc0001d40001cc0001c400025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001dbf0026be00263e0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001e3e00263d00243d0023bd0021bd00213d0020bd001fbd001ebd001dbd001cbd001c3d001b3d00273c0025bc00243c0022bc0021bc001f3c001e3c00273b00253b0024bb00243b0023bb00223b0021bb001d3b0026ba00253a0024ba0022ba00223a0021ba001fba0025b90023b9002139001fb9001cb90026b80026380025b80024b80024380023b80023380021b8002138001fb80026370025b70024b70024370020b7002037001fb70026360025b60025360024b60024360021b60020b6001f360026350025350020b50020350020b4001f34001eb400254a0020490022c80025470023460022460025c5001f44001e44001ec30020c2001d3e001abe001d3c001cba0020b80023370026b6002134002033001ecb0025ca00204a001eca0025c80020c7001ec50025c2001bc2001bc100273f001d3f001abf001cbe001dbc0026b5001f350024340020ca0025c9001ec90025c7001e45002743001dc3001d4300273e001dba0022360023b50023b40021b3001f4a001e49001e46001dc2001b40001c3e001db9002634001f49001d390025b40026c4002740001f38001bc4001f48001c44001e48002048001dc80024c9001dc9001fc8001cc4002235001fc9002645001bbc001e3a001cbb001c3b0021c9) (fromWords 192 0x64c700624700e4c60063c600a4450063c50063450062c500a2450061c501614500604500a1c400e14400a0c400604400a44300e3c300634300e2c302e2430061c300614300a0c3006043005fc300a6c200664200e4c202a44200e3c20562c20562420061c20061420060c200a04200664100a5c100a5410264c101a4410223c103e3410362c103a24100a1410060c1006041005fc1005e41005dc100e5c000e54002e4c003e44003e3c003234003e2c004224005e1c000e1400360c0036040009e400125bf00e53f02a4bf03e43f0463bf04233f0362bf05a23f04a1bf03613f0ae0bf06603f005fbf011f3f005ebf00663e00e5be00a53e0224be03243e03e3be05e33e05a2be04e23e0661be07613e0720be04603e019fbe015f3e005ebe005dbe0165bd03253d0324bd01e43d0263bd03e33d04e2bd05a23d03e1bd03a13d05e0bd03203d015fbd009f3d005ebd00663c0065bc01253c0164bc02643c03e3bc04633c03e2bc04a23c0521bc03613c0220bc01203c015fbc005f3c00663b00653b00e4bb0163bb03633b0322bb02e23b0561bb03613b00a0bb00e03b00df3b009ebb00663a00a53a0164ba01643a0323ba03633a02e2ba01e23a02a1ba03213a0160ba00a03a009fba009f3a00663900a5b900a53900e4b901a43901a33902a2b902e2390321b90261390160b9012039009fb9005f3900663800a4b80164380063b80222380261b800e138005fb80065370064b700643700a1b70065b600e5360064b60062b600613600a0b602234202e1c1005e3d01643b01a3b90063b7), 27, true)

end A326169Proof

-- Audited module AntAnts217
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_217 :
    (step checkpoint216.1).ants = checkpoint217.1.ants := by
  decide +kernel

end A326169Proof

-- Audited module AntBlack217
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_217 :
    (step checkpoint216.1).black = checkpoint217.1.black := by
  decide +kernel

end A326169Proof

-- Audited module AntEggs217
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_217 :
    (step checkpoint216.1).eggs = checkpoint217.1.eggs := by
  decide +kernel

end A326169Proof

-- Audited module AntBlock217
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event216 : hasMating checkpoint216.1 = true := by
  have ha : checkpoint216.1.ants[3]? = some (⟨(-2, 2), 1, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint216.1.ants[154]? = some (⟨(-2, 2), 2, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at217 : audit 217 = checkpoint217 := by
  have hstate : step checkpoint216.1 = checkpoint217.1 :=
    colony_eq_fields check_ants_217 check_black_217 check_eggs_217
  have hcheck : auditBlock 216 1 checkpoint216 = checkpoint217 := by
    calc
      auditBlock 216 1 checkpoint216 = (step checkpoint216.1, 27, true) :=
        late_audit_of_mate 216 checkpoint216.1 (by decide) event216
      _ = checkpoint217 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 217 = auditBlock 216 1 (audit 216) := (block_eq 216 1).symm
    _ = auditBlock 216 1 checkpoint216 := congrArg (auditBlock 216 1) audit_at216
    _ = checkpoint217 := hcheck

end A326169Proof

-- Audited module AntData218
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint218 : Colony × Nat × Bool :=
  (packedColony (fromWords 551 0x23450020430126c2001dc10121bf01263e001dbe01243c00203c012638011fb80022b60023b700e5480162c800e4450160c60162c500e34100e6c000e1c000df3f015e3e00de3b00e43a00e6b900e3b801653900e5b60163b80162380164b6016035015fb50161470125c701a34701a14700a0c50023c300214000a5be01224001a5bf0025bd019e3e00a43b0026ba01a4bc009f3a0026b901223b01a5b901213801213601e1c6005e4100e03d00e53c015d400064bd00e33b00e3b90163bb01613b0063380060b80160ba00e53500e0b4005f3500a4450122470022c3002343019f4400a441002041009d3f01264001224200a53c011e3e009d3e00a53d00a4bb00a33b01223f0021ba009f3b011ebb0025ba0024360020b601a4370021350064c601624801624601e04401e54300654200614201dfbe01e4bc015dbc0061b900e4340060b600613901a3c50024c701a1c900a243009fc50024c500224500a4c001a34000a24201a1c300a2bc001d3c00a1bb01a3bc01233e00a03a0121b701a6390021b201244501e3480065440060c401e6c30060c301dfc3005fbe01603e01df3d005fbc01653b00e4b900603a00e6b50162bb01e13600e03501613700614301e4b601a447019f460021c300a3c00121c5011fc301a1440125bf0120c100a53e0124c100233b019e3d0123bd01213b009fbc00a4b500223a00253800a13301e3c600e1c2016540005cbe00debf01e1be0065bd00e2bb01603b01e53901623900e2b501254701a44801a5c0001f3b01a4b900203d0123b90126b60022c50021c100e3c401e0c20063c00160c200debe005e3f00663c00e03e01623f0066b801debc0061bb00643b01e0ba005eb500dfb400a4460122c4019dc300223c01a642011f3e01a63b011cbc0024b700a33c019fbb00214301e14400e53f01deba00e43901e63700e0b900e2b70027c300a1430022bf001d3f01204200243d0120ba01a53901263d00dfc4015f3f00663a0067bc01e0be01e43801623a0162bd01e4ba00e1b500df360024440126c3009fc400a53800253d00a5b50025340121b500e24601e2c401e5c101dcbf01663d0164bf00e73f01dd3801e13d0065b60162bc01e4b700e03901e13b0161bc00234601a346019fc200a4b700a0b9019f3d009f3900253b01e1c401e04201e2bf0065ba01e0bb01e63c01e1b60161be01653801e13a0061b80124c80027c200a2b901233601a03b00a13f01e5c8005dc20163c1005fba00deb800e1b900e0b201e0380024c301a23e001ec40121bb00a5c10122c20021c001df4001e1bd015fc400e3ba00623c015fc2015f400162be0067bd00df3900603901653e00613a0064be0060c000a2c6012340019d4301a04200213f0024420121bc0123bb01a3c3002440005bc400e33901663f00673b005ebe005e4201e4b800dfbb009abd01243f0125be0024b800a23c00a3bf00624301e5c20164450162400161c100e2b801e2c100624101634200e5b500de3d01234800213a0124bf0120bb00a34201253700634601ddc001e3c10161c3015f3d00a2bf01a3c40022c1019fc10020be00273f00a3ba00243b00263f00a2bd01e24401e63d01e3c20061c401e43700e1b701e0c001e64101e23b01614101e23c00e0bc00214700a3be00a0bd0120bd0123be01243e0122c000e2c20164c400e13c01653f00deb901e2350162c101643701a2c901a0c800a33d0023b501e24201e5be016537015fbd00a34401a0bf0025bc01a4390122be009e4000deca00e03a0064ca01de3a01633f00e33a00a2ba00a1c200213c00a3c1011ec10061bd0166bd01a4440021440121c701253601a241016543005c4101e2bd00623b01224600a0be01a54001213e01e0bd00e53a00e3bf019fbd01a44000a13d0023c101a03e0066be005fb900634101ddbd0063b9005f3c0124c001a03d009eb500a2bb012441009fb700a33801e43d00e43f0165bb00a1be019ebd0124c2002443019ec701634000613c00633a00a03f00a2b8019d3a01253901df3c019f4200a1bd01213200e23d0062ba015fbf01613e00653a00e4bb01a43f019fb30120c00124b9012337011f3301a1380061c6011fbf00653600e2be0023390024bd00a23f005dc000e3be01a33501a44200a1b800dc4201df3800e3c000e340019eba01e63601e2bc01a04600a04000a43a0161ba00e138009d3c002541019e3c0123c001e43e0027420160410165c101234201214a011fbe001bbc0062c30161450026b80060450020c2009f4000664701dec9005f430160bf0026410020bf019cc1) (fromWords 252 0x23490022490024c80024480021480024c70023c70022c70021c7002147001f470026460022c60021460020c6001fc60023450022c50020c5001fc50025440022c40022440021c4002144001fc40025c30025430024430023430022430021c30021430020c3002043001fc3001e43001c43001bc30026420025420024c20024420022c2001fc20026410025410024c10023410022c10020c1001f41001dc1001d410025c00024c00022c00022400020c0001fc0001ec00026bf00263f00253f00243f0023bf00233f00213f00203f001ebf001cbf00253e0024be00233e00223e001ebe001dbe0026bd0025bd00253d0024bd00233d0022bd00223d00203d001f3d001e3d0027bc0026bc00263c00253c0024bc0023bc00233c00223c00213c0020bc00203c001fbc001ebc001cbc001c3c001b3c0027bb0026bb00263b00233b0022bb00213b0020bb00203b001fbb001f3b001ebb001e3b001dbb00273a00263a0025ba00243a0023ba00233a00213a0020ba00203a001f3a001eba0026b90026390025390024b90024390023390022b90022390021b90020b9002039001f39001eb90025380022b80022380020380026b70025370023b70022b70022370021b7002137001f370023b60022b60021360020360025b50024b5002435002335002135001fb50024b4002034001fb40020b3001eb30021320020b2001e4a0023c90020c90021c8002347002546002046001f460025c4001dc4001cc3002741001ec1001dc0001d400026be001dbd001c3d00273c00273b001d3b001cb90026b8001fb7001f360020350020b400254a0020490022460025c5001f44001ec3001d3e001abe001d3c001cba0021340025ca00204a0025c8001ec5001bc2001bc100273f001abf001cbe0026b5002434001ec90025c7001e45001d4300273e0023b4001f4a001e49001e46001dc2001b40001c3e001db9002634001f490025b4001f38001bc4001f48001c44001e48002048001dc8001dc9001fc8001cc4002235001fc9002645001bbc001e3a001cbb001c3b0021c9) (fromWords 197 0x64c700624700614700e4c60063c60063460062460061c60124450063c500a2c500a2450061c50161450060450064440063c400e1c401214400a0c4006044005fc400a4430123c300634300e2c302e24300a1c300614300a0c3005fc300664200e4c202e44200e3c202634205a2c205a2420061c200614200a0c200a04200a64100e5c100a5410264c101e44102a3c103e34103a2c103e2410321c100a1410060c100a041005fc1005e4100e5c000e5400324c00424400423c003634003e2c004224005e1c000e14003a0c0036040005f40009e40005dc000663f0125bf01253f02a4bf04243f0463bf04233f03a2bf05e23f03613f0b20bf06603f005fbf015f3f005ebf0125be00e53e0224be03243e0423be05e33e05e2be04e23e06a1be07613e0760be04a03e01dfbe015f3e005ebe0165bd03253d0324bd02243d0263bd03e33d0522bd05a23d0421bd03e13d0620bd03603d015fbd009f3d005ebd009e3d00a63c0065bc01253c0164bc03e3bc04633c0422bc04e23c0521bc03613c0220bc015fbc009f3c00663b00a53b00e4bb01643b0163bb03633b0362bb03223b05a1bb03613b00a0bb00e03b005fbb00df3b009ebb00663a00a53a0164ba01643a0323ba03633a02e2ba02223a02e1ba03613a0160ba00a03a009fba009f3a00663900a5b900a5390124b901e43901e3b901a33902a2b902e2390321b90261390160b9012039009fb9005f3900653800e4b801643800a3b80222380261b801213800653700a4b700643700e1b70065b60125360064b600613600a0b60061b50060350066c20461bf02243c00e03c), 27, true)

end A326169Proof

-- Audited module AntAnts218
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_218 :
    (step checkpoint217.1).ants = checkpoint218.1.ants := by
  decide +kernel

end A326169Proof

-- Audited module AntBlack218
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_218 :
    (step checkpoint217.1).black = checkpoint218.1.black := by
  decide +kernel

end A326169Proof

-- Audited module AntEggs218
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_218 :
    (step checkpoint217.1).eggs = checkpoint218.1.eggs := by
  decide +kernel

end A326169Proof

-- Audited module AntBlock218
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event217 : hasMating checkpoint217.1 = true := by
  have ha : checkpoint217.1.ants[16]? = some (⟨(2, 5), 3, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint217.1.ants[12]? = some (⟨(2, 5), 0, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at218 : audit 218 = checkpoint218 := by
  have hstate : step checkpoint217.1 = checkpoint218.1 :=
    colony_eq_fields check_ants_218 check_black_218 check_eggs_218
  have hcheck : auditBlock 217 1 checkpoint217 = checkpoint218 := by
    calc
      auditBlock 217 1 checkpoint217 = (step checkpoint217.1, 27, true) :=
        late_audit_of_mate 217 checkpoint217.1 (by decide) event217
      _ = checkpoint218 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 218 = auditBlock 217 1 (audit 217) := (block_eq 217 1).symm
    _ = auditBlock 217 1 checkpoint217 := congrArg (auditBlock 217 1) audit_at217
    _ = checkpoint218 := hcheck

end A326169Proof

-- Audited module AntData219
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint219 : Colony × Nat × Bool :=
  (packedColony (fromWords 571 0x22470121470023c60023460122c50021c5002045011fc40124c2001e41001f400021be011ebe0122bd01263b011fbb0121b90023b80121360026c200e34400e0420166c300ddc00161c001663f00ddbd01643d00e03b016639015fb900e2b500e3b60025c801a2480024c501214601234500a2c1002740002240001fbf019dbe009dbb00a3ba00a6390024380125b900263601a3380122b801a4360120b50120350121c701e5c60163480161480060c60063c400614100e5bd01e23f01e5be00e5bc01de3d00e43a0066bb0164bd005f3b00e6b801623c01e5b801613901e135012246009dc1009fbd00a4bc011dc000253d00a2bb00243901a33b0121bb00a2b800a03801213a0025b500a034009eb500e4440162480062c400e342015f4500e44000604200dd3e01664101624300653d015e3f005d3f00653e00e4ba00633c0162400061bb005f3c01deba00e5b90064370060b701e43600e13400a44601a1c80122c60120c401a4c30025c200a0c201203e01a43c019d3c00223900a3b400a03600a0b901e3c400e4c60161ca006244005fc60064c60062460064c101e33f00e2410161c400e2bb00dd3b00e1ba0163bd01e33d00603b01e1b601663a0061b30164460123c80025c400a044012743002143019f43009f3e019fbe019ebd00203c01a4bb00a4390020ba00a63501233b01a0b6009fb50121b70021c301253601e446015f4700e1c200e3bf0161c601dfc20161450165c001e0c000653f01e4c000e33a015e3e0163be01e13a005fbd0064b600623b00e53700e13201244600224201a4c0001d3e009e3f01223e00263d00a23b0120bb01a4b90122b90023350165480164490165c100df3a0164ba00e03c0163ba0166b700e2c40061c200244401214200a34001a042009e3e009dbf0026bc0020be01a1bf002738019e3c00a13b00a3bb01a03a009e35009f3400e44501e2c301ddc200e23b016643015f3f01663c01dcbb0064b800633d015fbc00e14201a0c400a4bf019e3a00a3b90126b700a03900a2370067c40061440062c0005d4001604300643e01e0b901653a01663e009f44019ebf0026ba00283c01213e0124b801a1ba01233d01253a002235009eb60064450166c4005fc500653900e53c0065b60065350161b600a1c601a244012641019c3f01a5bd01a43f00a6bf011db80121bd00a53601a23c012537009fb901a0bb01a13c00634701e345015fc300e4b60060ba015f3e005f3a00653c01a1440120c201233f00263a01a03b01a5bc01223601a13e0125b801a0ba00a13801e4c70067c30062ba01633701603c00614001a548001e4201a341009f3a001f3800a13900a032019fb80064c401623f005ec50161bc00e5c001e2c10061c1011fc001223d01204400a33a0022bc012042019ec001a23e00a73d009eb90020b90125be0021ba00253e0021400062c7016341015d4401e04100e13e00e4410161bd0163bc01e3c2006441001c4400a2b90126bf0027bb001f3e009dc2012538009f3b00dabc01e43e0165bf0064b900623d0063c00022c301264201a3c50122c001a14100a23801a24100a1c101a2c200a535009dbd01634900e1390164c001e0ba00e34101e53600a2c6019d40012441012243011fbd00e2be01e3c300e2c001dfc00060bf00e73e0063bb00643c00e63e0062be01a1c40126bd0124420022440124b700a13701a04001a5c10122bb01a0c101a1bc00a03c00e14600e3bd00e0bc0160be0163bf01643f01e2bf00a24201a44400a0bc0125bf009e3901a1b501234101a3b701e2c801e0c700633e0063b60122c201263e0125b7019f3d00e34301e0be0065bd01643a0162bf00de3f001f4a009fba00a44a019dba0123bf00a2ba00e2b900e1c100e13b00e3c001dec000a13d01273d01e44300e14301e1c601653701e2400125c3009bc101a23d00a1bb01e24500e0bd01e53f01613f01213d0025ba00a33f01dfbc01e43f00e13c0063c201e03d00273e009f390023c1019d3d00a339009ebc01e4bf01603e00deb40062bc016442005fb800e3370124bd00a3bf01a53b00e1bd01debc01e4c100e44201dec601a2c00021bc0023ba0060400062b901dd3901e538011fbc01df4100e1bc01e13100a1bd00a23a019f3f01a0be00a4ba00253b01644001dfb201e0bf01e4b8016338015f3401e13700a146015fc000a4b600233e00e33800e4bc00e23e001e4000243e01633601644300e1b7001cc2019eb80024400023c0015ebb0126b601233c01604700e03f00643b01a13a0021b8005d3d00e54001de3b0163c10124be006743019fc101a54101634301614b015fbf00dbbb00a24301a0c500e6b7009fc50060c300df3f00a5c7019e49009ec301a03f00e6400060c001dcc0) (fromWords 254 0x24ca00214a001eca0022c90025480023480022c80022480020c8002647002547002447002247001ec70024c60024460023c60023460021c60024c50024450023c50022450021c50021450020450024c40024440023c40023440020c4002044001ec40027c30026c30024c30023c30022c3001f43001dc30027c20027420026c20025c20023c20023420022420021c20021420020c2002042001f42001e42001c420025c10024410023c10022410021c1002141002041001fc1001e41001cc1001c410026c00026400025400024400023c00023400021c0002140002040001f40001e400025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001e3f001d3f00263e0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001e3e0027bd00263d00243d0023bd0021bd00213d0020bd001fbd001ebd001abd0025bc00243c0022bc0021bc001f3c001e3c001dbc0025bb00253b0024bb00243b0023bb00223b0021bb0026ba00253a0024ba0022ba00223a0021ba001fba001d3a0025b90023b9002139001fb90026380024b80024380023b80023380021b80021380020b8001fb8001eb8001d380026370024b70024370023370026b60026360025b60025360024b60024360023360021b60020b60025350023b50022b50021b5001f35001eb5002534002133001fb3001f330021b20023490022490021480023c70022c7001f47002646002146001fc60025c3001e43001c43001bc3001f41001d41001fc0001ec00026bf0026bc001c3c001b3c0027bb0026bb001dbb00273a0026b7002237001f370023b60020360024350024b40020340020b3001eb3001e4a0023c90020c90021c80025460025c4001dc4001cc3002741001c3d00273c001d3b001cb900254a0020490025c5001ec3001abe001cba0021340025ca00204a001ec5001bc2001bc1001abf001e4500273e0023b4001f4a001e49001e46001b40001c3e001db9002634001f490025b4001f48001c44001e48002048001dc8001dc9001fc8001cc4001fc9002645001cbb001c3b) (fromWords 204 0x64c700e4c60064460062c600a24600a1c60061460124450063c500a24501614500a44400a3c400624400e1c401614400a0c400a04400674300a4430123c300a3430122c303224300a1c300614300a0c3005fc30066420324420123c202634205a2c205a2420061c200a14200e0c2012042005dc200a64100e5c100a54102a4c102244102e3c104234103e2c10422410321c100e1410060c100a041005fc10125c000e5400324c00464400423c00363400462c004624005e1c000e14003e0c003a040009e40009dc0005d400066bf00663f0125bf01653f02e4bf04243f04e3bf04633f03a2bf05e23f0461bf03613f0b60bf06a03f009fbf019f3f005ebf005e3f00663e0125be00e53e0224be03643e0423be05e33e05e2be05223e07a13e07a0be04a03e01dfbe019f3e005e3e00673d01a5bd03253d0324bd02243d02a3bd04233d05e23d04a1bd04213d0620bd03603d019fbd009f3d005ebd009e3d005d3d00a63c00a5bc01253c0164bc02643c03e3bc04a33c0422bc04e23c05a1bc03a13c0220bc01203c015fbc009f3c005ebc00e53b00e4bb01643b0163bb03633b03a2bb03223b05e1bb03613b00a0bb01203b00df3b009ebb00a63a00a53a01a4ba01a43a0363ba03633a02e2ba02223a0321ba03613a01e0ba00a03a009fba009f3a00a63900e5b900a5390164b901e43901e3b901a33902e2b902e23902a13901a0b901203900dfb9005f390065380124b80164380063380062b80222380261b8012138005fb80066b700a53700a4b70064370063370121b70061370065b60165360064b600a0b60061b5006035005f340062c500a4c20661be04e2bd02e1b90063b8), 27, true)

end A326169Proof

-- Audited module AntAnts219
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_219 :
    (step checkpoint218.1).ants = checkpoint219.1.ants := by
  decide +kernel

end A326169Proof

-- Audited module AntBlack219
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_219 :
    (step checkpoint218.1).black = checkpoint219.1.black := by
  decide +kernel

end A326169Proof

-- Audited module AntEggs219
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_219 :
    (step checkpoint218.1).eggs = checkpoint219.1.eggs := by
  decide +kernel

end A326169Proof

-- Audited module AntBlock219
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event218 : hasMating checkpoint218.1 = true := by
  have ha : checkpoint218.1.ants[3]? = some (⟨(-1, 1), 1, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint218.1.ants[1]? = some (⟨(-1, 1), 0, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at219 : audit 219 = checkpoint219 := by
  have hstate : step checkpoint218.1 = checkpoint219.1 :=
    colony_eq_fields check_ants_219 check_black_219 check_eggs_219
  have hcheck : auditBlock 218 1 checkpoint218 = checkpoint219 := by
    calc
      auditBlock 218 1 checkpoint218 = (step checkpoint218.1, 27, true) :=
        late_audit_of_mate 218 checkpoint218.1 (by decide) event218
      _ = checkpoint219 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 219 = auditBlock 218 1 (audit 218) := (block_eq 218 1).symm
    _ = auditBlock 218 1 checkpoint218 := congrArg (auditBlock 218 1) audit_at218
    _ = checkpoint219 := hcheck

end A326169Proof

-- Audited module AntBoolEq
namespace A326169Proof
open OMA.S_oeis_a326169

theorem list_eq_of_bool_check {α : Type} [DecidableEq α]
    (a b : List α) (h : a.isEqv b (fun x y => decide (x = y)) = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.isEqv_cons_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1, ih b h.2]

end A326169Proof

-- Audited module AntStaged
namespace A326169Proof
open OMA.S_oeis_a326169

def movedOn (s : Colony) : List Ant :=
  s.ants.map (advanceFrom (Std.TreeSet.ofList s.black).contains)

def stage (moved : List Ant) (black : List Cell) (eggs : List (Cell × Nat)) : Colony :=
  let newBoard := Std.TreeSet.ofList black
  let occupied := arrivals moved
  let oldEggs := Std.TreeMap.ofList eggs
  let hatched := eggs.filterMap fun (c, e) =>
    if decide (0 < e) && !occupied.contains c then some ⟨c, 0, !newBoard.contains c⟩ else none
  let remaining := eggs.filterMap fun (c, e) =>
    if !occupied.contains c && decide (1 < e) then some (c, e - 1) else none
  let newEggs := occupied.toList.filterMap fun (c, m, f) =>
    let count := min m f + oldEggs.getD c 0
    if 0 < count then some (c, count) else none
  ⟨moved ++ hatched, black, remaining ++ newEggs⟩

theorem step_eq_stage (s : Colony) :
    step s = stage (movedOn s) (flipOccupied s.black s.ants) s.eggs := rfl

theorem take_drop_eq {α : Type} (k : Nat) {xs ys : List α}
    (h1 : xs.take k = ys.take k) (h2 : xs.drop k = ys.drop k) : xs = ys := by
  calc
    xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
    _ = ys.take k ++ ys.drop k := by rw [h1, h2]
    _ = ys := List.take_append_drop k ys

end A326169Proof

-- Audited module AntData220
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint220 : Colony × Nat × Bool :=
  (packedColony (fromWords 588 0x24c7001dc20126bf01263e011f3e011e3e001d3d01243c001ebc01253b001f3b00263a002639012138011fb80126b701233700e24601614800e3c500e3450162c600e1c400e044015fc50164c300de4000df3f00e1bd015ebf0162be01663c015fbc0161ba00e3b701613700e6c100a2c4009fc2012743001e4001224001a5bf001e3d0124bd0020bb01a5b901203900a23500a3360065c901624900e4c401e14501634600e2c000674100624100dfbe01ddbd005dbc00e3b900e63800e43701e5b800e6350163390162b90164370160b60160360161c80126460123c80121c800a0460024440021c100263d01a1bf01a53e00a53c011ebd0024ba00273b01a43d009ebb00273801a1bc0126380121b90121b501624700ddc0005fbe00e4bb015dc100653e00e2ba00643a01e33a01e1ba00e2b700e03701613b0065b6006035005eb600a3c40122c800a24400a2c2019ec500a3c00020c2001dbe01a5c101a1c300a4bd011ebf001dbf00a4be00a43a00a2bc01a1c000223b001fbc011f3a00a5390024b700a03701a3b600a0b40064470161c90162c701e0c30164c400e5c10060c301e03d01643d01dd3b00623a0063b500603700e0b801a34400a44601a14a00a1c400204600254600a1c600a4410123bf00a1c101a14400233b009cbb00a13a01243d0123bd009fbb01a13601a5ba00a1330124c60163c900e5c3006045016744006144015f44005f3f015fbf015ebe00603d0164bc00e4380060bb00e63401633c0160b700dfb40161b80061c401e53501a3c6011fc700a14200243f0122460120420121c501a54001214000a4bf0125400023ba011ebe01243e0121ba00203d0025360022bb0025b70021b201e44500e24101e4bf005d3f005e4001623f00e63c00623c0160bc01e4b80162ba0063360125c801a3c9012641001fba01253a0020bc01a33a01273700234400224200e44301e141006341016043005e3f00ddbe00e6bb00e0bd0161c0006739015e3d00e13a0063bc01e03900de3400df3300a3c501a243011e4200a1bb01a5c3011fbf01a5bc019c3b00253800a2bd019f3c00a0c20160c50064c001de390063ba01e6b600e03800623800a74400a0c400a240009cc0019fc30024be0121390125ba0126be00df4301debe00e6b900683d01e13d01e4b70161bb01633e01e53900623600deb50024c501a644009f4500a4b90025bc0026360025b50122360061c701e24301664201dc3e01e5bc01e43e0066c0015db901e1bc00653701e23b016538005fba01e0ba01e13b00a2c70123c5019f4300a43600a03a011fbe009eba00a4bc01e14301e0c101634000663b01e03a0165bd01623701613f0165b901e0b900613901254700284300233a0123b7019fbc0021c001654900de4101e34000df39005f3900613a00e031015fb90025440122bf001f4501223c00264001234100224101dfbf01623e01e04300e33900e2bb01e041015ec101e23d00e73c00deb80060ba01e5bd00e1b900653f00e13f00234701a2c1019cc4019fc100a0be00a3c101223d01a33c01a3420024c100dc4300e2b801e6be00e7ba00df3d00ddc101653900df3a001b3c01a3be01263f00a43900a1bd00244000e2c20166430163c60162c101614200e2370162420061c201e2c100653600ddbc0123c900a0b901a44001213a0023c101a4b600e2c501dd3f01e44001624401dfbc00a23e01a343002340019f4000213f00a6be00243b0024bc00a5be00233e01e1c30166be01644300624501e4b600e1360160410165c20162bc01e0c00161bd00e03b00a0c600a33d00213c01213e01a33f01a3bf01a23f00624301644500e0bb01e5be00de380161b601634201e3b601a24801214700a2be0024360162c301e63d0165b801df3c0023c301a03e00a53d01a3ba01233f009dbf00df49005fbb00e44901ddb90163c00062bb00233900a1410021bb00a340019e4000613e01673e0124c30021c301a14601a4b70122c001e5c2005bc201e23c0061bc01a1c500a03d0125bf01a0bf01e13c0065bb00e33e01203c0124bf0021bc0024420120bd00e73d00df3800e3c001dd3c00e33800debb01a43f0120be001f3400233c01a3c200203800a2b70164be00e3be01653c00a13d011f3c0125410024c2011f4601e2bf00e1bb0063bb0020c000a239011db90125b8015fbd019ec100a13c0121b10061be00623b015f400160bf0064bb00e53a0124c001203201a03f01a4380123b8019eb40121b70061470120400064b700633f00a2b800253c0022be00de3f00e43d0123b601a3c3002237005cc3015eb900e43f00e3bf019e3b01e6b501633d019fc70020bf0024bb01e13900e1b7009cbd00a4c0011ebb0124410164bf00a6c3015fc201e54001a2c301a0cb01203f001c3b00e24201e0c400a63700dfc400a043009ebf00e5c6015e4a005ec401e03e00a5c000a040011d40) (fromWords 266 0x214b00244a0021ca0024490025c80023c80025c70024c70023470021c70021470020c70020470025c60022c60022460020c6001ec60023450022c50020c5001fc5001f450027c40026c40022c40022440021c4002144001fc4001f44001d440027430026430024430023430022430021c30021430020c3002043001fc30026420024c20024420022c2001fc2001dc2001cc20026410025410024c10023410022c10020c1001dc10027400025c00024c00022c00022400020c0001dc0001d40001cc000263f00253f00243f0023bf00233f00213f00203f001ebf001dbf001c3f00253e0024be00233e00223e001ebe001dbe001d3e00273d0026bd0025bd00253d0024bd00233d0022bd00223d00203d001f3d001e3d001dbd001d3d00283c00263c00253c0024bc0023bc00233c00223c00213c0020bc00203c001fbc001ebc001d3c001abc00263b00233b0022bb00213b0020bb00203b001fbb001f3b001ebb001e3b001bbb00263a0025ba00243a0023ba00233a00213a0020ba00203a001f3a001eba001e3a001dba0026390025390024b90024390023390022b90022390021b90020b9002039001f39001eb9001e39001d390027380026b80025b80025380022b8002238002038001f38001db80025b70025370023b70021b70021370020b7002236002136001eb60026350025b50023350022350021350020b5002035001fb5001e35001f34001eb40021b3002132002032001fb20021310024ca00214a001eca0022c90020c8002647002547002447001ec7001ec4001dc30027c2002742001f42001c42001cc1001c410026c00027bd001abd001dbc0025bb001d3a0026380020b8001d380026370023b5001f35002534002133001fb3001f330021b20022490023c7002646001e43001c43001bc3001d41001c3c001b3c00273a001f370024350024b40020b3001eb3001e4a0023c90020c9002546001dc4001cc3002741001c3d00273c001cb900254a0020490025c5001abe001cba0025ca00204a001bc2001abf001e45001e46001b40001c3e001db9002634001f490025b4001f48001e48002048001dc8001dc9001fc8001cc4001fc9002645001c3b) (fromWords 213 0x62c700614700e4c60064460062c600e24600a1c600614601244500a3c50062c500a2450161450067440064c400a44400a3c400634400a24400e1c401a14400e0c400a0440067430065c300e4430163c300a3430122c303624300e1c300614300e0c3006043005fc3005f4300664200a4c20324420123c202634205a2c205e2420061c200e14200e0c2012042005fc200a6410125c100a54102a4c102644102e3c104634103e2c10422410321c10121410060c100a041005fc1005dc10125c000e5400364c004a4400463c003e34004a2c004a2400621c000e1400420c003e04000de40009dc0005d4000663f0125bf01653f0324bf04643f0523bf04a33f03a2bf05e23f0461bf03a13f0ba0bf06a03f009fbf019f3f009ebf005e3f005d3f0066be0165be01253e0264be03643e0463be06233e0622be05623e0661be07e13e07e0be04a03e021fbe00673d00663d01a5bd03253d0364bd02643d02a3bd04633d04e2bd05e23d04e1bd04613d0660bd03a03d019fbd009f3d005ebd00de3d00e63c00e5bc01653c01a4bc03e3bc04e33c0462bc05223c0621bc03e13c0260bc01203c019fbc009f3c00e4bb01643b0163bb03633b03a2bb03623b0621bb03613b00a0bb01203b00debb005c3b00e53a01a4ba01a43a03a3ba03a33a0322ba02223a0321ba03a13a0220ba00e03a009fba00df3a00e5b900e5390164b901e43901e3b901e33902e2b902e2390321b902e13901e0b901203900dfb9005f3900663800a5380124b801a4380063b80063380062b80222380261b800a5370124b700a4370063b70062370161b70061370065b60165360064b600623600613600a0b60061b5006035005f34015f3e02243c00a53b009f3b00663a00663900e138), 27, true)

set_option maxRecDepth 100000 in
def moved220 : List Ant :=
  (packedColony (fromWords 571 0xe24601614800e3c500e3450162c600e1c400e044015fc50164c300de4000df3f00e1bd015ebf0162be01663c015fbc0161ba00e3b701613700e6c100a2c4009fc2012743001e4001224001a5bf001e3d0124bd0020bb01a5b901203900a23500a3360065c901624900e4c401e14501634600e2c000674100624100dfbe01ddbd005dbc00e3b900e63800e43701e5b800e6350163390162b90164370160b60160360161c80126460123c80121c800a0460024440021c100263d01a1bf01a53e00a53c011ebd0024ba00273b01a43d009ebb00273801a1bc0126380121b90121b501624700ddc0005fbe00e4bb015dc100653e00e2ba00643a01e33a01e1ba00e2b700e03701613b0065b6006035005eb600a3c40122c800a24400a2c2019ec500a3c00020c2001dbe01a5c101a1c300a4bd011ebf001dbf00a4be00a43a00a2bc01a1c000223b001fbc011f3a00a5390024b700a03701a3b600a0b40064470161c90162c701e0c30164c400e5c10060c301e03d01643d01dd3b00623a0063b500603700e0b801a34400a44601a14a00a1c400204600254600a1c600a4410123bf00a1c101a14400233b009cbb00a13a01243d0123bd009fbb01a13601a5ba00a1330124c60163c900e5c3006045016744006144015f44005f3f015fbf015ebe00603d0164bc00e4380060bb00e63401633c0160b700dfb40161b80061c401e53501a3c6011fc700a14200243f0122460120420121c501a54001214000a4bf0125400023ba011ebe01243e0121ba00203d0025360022bb0025b70021b201e44500e24101e4bf005d3f005e4001623f00e63c00623c0160bc01e4b80162ba0063360125c801a3c9012641001fba01253a0020bc01a33a01273700234400224200e44301e141006341016043005e3f00ddbe00e6bb00e0bd0161c0006739015e3d00e13a0063bc01e03900de3400df3300a3c501a243011e4200a1bb01a5c3011fbf01a5bc019c3b00253800a2bd019f3c00a0c20160c50064c001de390063ba01e6b600e03800623800a74400a0c400a240009cc0019fc30024be0121390125ba0126be00df4301debe00e6b900683d01e13d01e4b70161bb01633e01e53900623600deb50024c501a644009f4500a4b90025bc0026360025b50122360061c701e24301664201dc3e01e5bc01e43e0066c0015db901e1bc00653701e23b016538005fba01e0ba01e13b00a2c70123c5019f4300a43600a03a011fbe009eba00a4bc01e14301e0c101634000663b01e03a0165bd01623701613f0165b901e0b900613901254700284300233a0123b7019fbc0021c001654900de4101e34000df39005f3900613a00e031015fb90025440122bf001f4501223c00264001234100224101dfbf01623e01e04300e33900e2bb01e041015ec101e23d00e73c00deb80060ba01e5bd00e1b900653f00e13f00234701a2c1019cc4019fc100a0be00a3c101223d01a33c01a3420024c100dc4300e2b801e6be00e7ba00df3d00ddc101653900df3a001b3c01a3be01263f00a43900a1bd00244000e2c20166430163c60162c101614200e2370162420061c201e2c100653600ddbc0123c900a0b901a44001213a0023c101a4b600e2c501dd3f01e44001624401dfbc00a23e01a343002340019f4000213f00a6be00243b0024bc00a5be00233e01e1c30166be01644300624501e4b600e1360160410165c20162bc01e0c00161bd00e03b00a0c600a33d00213c01213e01a33f01a3bf01a23f00624301644500e0bb01e5be00de380161b601634201e3b601a24801214700a2be0024360162c301e63d0165b801df3c0023c301a03e00a53d01a3ba01233f009dbf00df49005fbb00e44901ddb90163c00062bb00233900a1410021bb00a340019e4000613e01673e0124c30021c301a14601a4b70122c001e5c2005bc201e23c0061bc01a1c500a03d0125bf01a0bf01e13c0065bb00e33e01203c0124bf0021bc0024420120bd00e73d00df3800e3c001dd3c00e33800debb01a43f0120be001f3400233c01a3c200203800a2b70164be00e3be01653c00a13d011f3c0125410024c2011f4601e2bf00e1bb0063bb0020c000a239011db90125b8015fbd019ec100a13c0121b10061be00623b015f400160bf0064bb00e53a0124c001203201a03f01a4380123b8019eb40121b70061470120400064b700633f00a2b800253c0022be00de3f00e43d0123b601a3c3002237005cc3015eb900e43f00e3bf019e3b01e6b501633d019fc70020bf0024bb01e13900e1b7009cbd00a4c0011ebb0124410164bf00a6c3015fc201e54001a2c301a0cb01203f001c3b00e24201e0c400a63700dfc400a043009ebf00e5c6015e4a005ec401e03e00a5c000a040011d40) (fromWords 0 0x0) (fromWords 0 0x0)).ants

end A326169Proof

-- Audited module AntMove220Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_220_0 : ((movedOn checkpoint219.1).drop 0).take 256 = ((moved220).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module AntMove220Part1
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_220_1 : ((movedOn checkpoint219.1).drop 256).take 256 = ((moved220).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module AntMove220Part2
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_220_2 : (movedOn checkpoint219.1).drop 512 = (moved220).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module AntMove220
namespace A326169Proof
open OMA.S_oeis_a326169

private theorem tail_Move_220_1 :
    (movedOn checkpoint219.1).drop 256 = (moved220).drop 256 := by
  apply take_drop_eq 256
  · exact part_Move_220_1
  · simpa only [List.drop_drop] using part_Move_220_2
private theorem tail_Move_220_0 :
    (movedOn checkpoint219.1).drop 0 = (moved220).drop 0 := by
  apply take_drop_eq 256
  · exact part_Move_220_0
  · simpa only [List.drop_drop] using tail_Move_220_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_Move_220 :
    movedOn checkpoint219.1 = moved220 := by
  simpa only [List.drop_zero] using tail_Move_220_0

end A326169Proof

-- Audited module Antants220Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_220_0 : (((stage moved220 checkpoint220.1.black checkpoint219.1.eggs).ants).drop 0).take 256 = ((checkpoint220.1.ants).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antants220Part1
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_220_1 : (((stage moved220 checkpoint220.1.black checkpoint219.1.eggs).ants).drop 256).take 256 = ((checkpoint220.1.ants).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antants220Part2
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_220_2 : ((stage moved220 checkpoint220.1.black checkpoint219.1.eggs).ants).drop 512 = (checkpoint220.1.ants).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antants220
namespace A326169Proof
open OMA.S_oeis_a326169

private theorem tail_ants_220_1 :
    ((stage moved220 checkpoint220.1.black checkpoint219.1.eggs).ants).drop 256 = (checkpoint220.1.ants).drop 256 := by
  apply take_drop_eq 256
  · exact part_ants_220_1
  · simpa only [List.drop_drop] using part_ants_220_2
private theorem tail_ants_220_0 :
    ((stage moved220 checkpoint220.1.black checkpoint219.1.eggs).ants).drop 0 = (checkpoint220.1.ants).drop 0 := by
  apply take_drop_eq 256
  · exact part_ants_220_0
  · simpa only [List.drop_drop] using tail_ants_220_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_220 :
    (stage moved220 checkpoint220.1.black checkpoint219.1.eggs).ants = checkpoint220.1.ants := by
  simpa only [List.drop_zero] using tail_ants_220_0

end A326169Proof

-- Audited module Antblack220Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_black_220_0 : ((flipOccupied checkpoint219.1.black checkpoint219.1.ants).drop 0).take 256 = ((checkpoint220.1.black).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antblack220Part1
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_black_220_1 : (flipOccupied checkpoint219.1.black checkpoint219.1.ants).drop 256 = (checkpoint220.1.black).drop 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antblack220
namespace A326169Proof
open OMA.S_oeis_a326169

private theorem tail_black_220_0 :
    (flipOccupied checkpoint219.1.black checkpoint219.1.ants).drop 0 = (checkpoint220.1.black).drop 0 := by
  apply take_drop_eq 256
  · exact part_black_220_0
  · simpa only [List.drop_drop] using part_black_220_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_220 :
    flipOccupied checkpoint219.1.black checkpoint219.1.ants = checkpoint220.1.black := by
  simpa only [List.drop_zero] using tail_black_220_0

end A326169Proof

-- Audited module Anteggs220Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_eggs_220_0 : ((stage moved220 checkpoint220.1.black checkpoint219.1.eggs).eggs).drop 0 = (checkpoint220.1.eggs).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Anteggs220
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_220 :
    (stage moved220 checkpoint220.1.black checkpoint219.1.eggs).eggs = checkpoint220.1.eggs := by
  simpa only [List.drop_zero] using part_eggs_220_0

end A326169Proof

-- Audited module AntBlock220
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event219 : hasMating checkpoint219.1 = true := by
  have ha : checkpoint219.1.ants[3]? = some (⟨(-1, 0), 2, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint219.1.ants[28]? = some (⟨(-1, 0), 3, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at220 : audit 220 = checkpoint220 := by
  have hstate : step checkpoint219.1 = checkpoint220.1 := by
    rw [step_eq_stage, check_Move_220, check_black_220]
    exact colony_eq_fields check_ants_220 rfl check_eggs_220
  have hcheck : auditBlock 219 1 checkpoint219 = checkpoint220 := by
    calc
      auditBlock 219 1 checkpoint219 = (step checkpoint219.1, 27, true) :=
        late_audit_of_mate 219 checkpoint219.1 (by decide) event219
      _ = checkpoint220 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 220 = auditBlock 219 1 (audit 219) := (block_eq 219 1).symm
    _ = auditBlock 219 1 checkpoint219 := congrArg (auditBlock 219 1) audit_at219
    _ = checkpoint220 := hcheck

end A326169Proof

-- Audited module AntData221
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint221 : Colony × Nat × Bool :=
  (packedColony (fromWords 612 0x22c70121470024460122460027440025c3001f430124c2002342011fc2001e40001fbe01273d011e3d01233c011c3b0123ba0122390024380022370021b5012035011f3401263a00e4c600ddc10166c001663f015f3f015e3f00dd3c01643d00debb01653c00df3a00e63900e638016139015fb90166b801633800a1c601a0c800244500a2c501234600a1440020c401204501a443001ec0001fbf00223d011f3f01a23e0126bc01203c01a13a00a3370121b70027410062c5005fc301e742005e4101e23f01e5be00de3c01e4bc00e0ba01e5b801e03800623600e33500a5490122c90025440121c501a2c600a2400027c100a1c100203e019d3d001e3c00243900a5b80024b701a53800a5b50123b901233901a3b701a036019fb601a14801e64501e3c70161c900e0450064450061c200663e01e1be01653f00653d015ebe0064bb00673c01e43c005ebc00e73701e1bb01e63701e1b80161b601a1c7009d40009f3e00253b011e410025be00233a0024ba01a2ba01223a0023370020b70121bb00a5360020b5001f3600e3c30162c90062450062c301dec400e3bf0060c300ddbd01e5c00161c40064be01debe00ddbe0064bf00643b00e2bb01e1bf00623c00dfbb01df3900653a0064b800e03601e3b500e0b30024c701a14901a24701a04301a444002641002143019fbd01a3bd011dbb00a1ba002435009fb700a03801e34300e44501614b0061c500604700e54500e1c500e44001e3be00e1c001614500e33a00dcba00613b01643e0163be005fbc0161370165bb0061340164c7012449002643009fc501a6c40021c4011fc4009ebf019f3f011f3e0020bd01253c0024b800213b00a5b40123bc01213700203401a1380022440125b501e3c5015fc800e14100e43e01e2450160430161c601e53f01614100e4be01654100e3b901debd01643f0161bb00e03c00653700e2ba00e5b600e1b10124c50022c101253f009cbf009dc001a1bf00a5bc0022bc01213c01253801a23a00a2b601e5c70163ca01e640005fbb01653b00e0bb01633b01673800634500624300a3c30121c10023c10120c3009dbf009d3e00273b00213d01a14000a6b9011ebd00a0ba00243c019fb9001eb4009eb300e3c4016244015e4300e1ba01e5c2015fc001e5bb015c3c00e5370062be01df3b00e0c1012145002540019db900243a012736009fb80022b800e74300e0c3006241005cc1015fc400e4bd01613a01e5b90166bf001fc3019e3e00273900a7bd0121bd01253701a13b0123be01a4b90022b6001f350064c601e643005f460064ba0065bd00663700e5b401e23500224701a1c30126c2019bbe01263c0124be002740011e3901223c0025b70122bb0125b8009f3a01a03a01a0bb00e2c60163c601df4200e43500603b015fbf005ebb0064bd01a0c301a04101a2c00026bb019fba01263d01a1b70121bf01a53901a03900a0b901e54600684400e33901e3b6015fbd0061c101a4c9001ec10123c0009eb9001fb90021ba0020b1019f390065450162c000df4401e23b00664101e34000624201203f0122be019fc300a2b900a23b0120c1019e4101a1bd00a6bc001f3800213a01a53d00a1390025bf00a0bf00e3460162c2015cc501dfc000e0bd00e3c001e23c01633d01e34100e4c0009bc300a23801273e00283a009ebd009d410125b9009eba00db3b01e3bd01e63e00643a00e1bc00644100a2420126c301a34601234101a0c20022b701a1c200a14201a24100a4b6009d3c01e3c80060ba01e43f01e1390063c201e4b500a245011dbf0124c00122c4019f3c00623f01634400634101df3f00e13e00e6bd00643c00e4bb00e5bd00e33d01a14301a63e0124c300a1c501253600a0b6019fc101a54201a23c01a04001a13d009fbb0060c700633e00e13b01613f0163400163c001e23e0022c301a3c500a03b01263e001eb801a13601a2c201243601e24701e14600e2bd00643701a2430126bd012638011fbc0063c401e03d00653e0163bb01e33e005dc0009ec900203b00a3c9019d3901a34000233b00e33800e1400061bc00e33f01de3f00a0be01a6be0164c400e1c201e14501e4b601e2bf012642001c4201a1bc00a13c01e1c400603e0165c001e0be01a0bc00263b00a2be01e03b0164c00061bd00e4410160be00a6bd009eb8002440019cbc0023b8009e3b0164400160bf00df3300e33b01e3c100e03700e2b601253e00243e0125bc00e13c015f3d01e54000e4c1015f4701233f00223b00a33b00e0bf00623a01ddb801e5b7019f3d01dec000613d0161b200a13e00a1bb019ec001a03f00a43b0025ba01e4bf01e03101604001e4370163b9015eb501e1b60021c701604100a4370023bf0062b900e53b0062bf001ebf0024bd0163b701e3c2006238001d43011f3900a3bf00a33f015e3c0127350123bd01dfc60060c00064bc0121b900a13700dcbc0064c101deba01644201a43f00e6c20120420125c001e2c201e0ca01e03e00dc3a0022c2012144006638009f44006044005ec000a546011eca001f440120be0065c100e03f01dd3f) (fromWords 260 0x20cb0025c90025490021c90022c80022480021c80021480022c7002247001fc70024c60024460023c60023460021c6002146002046001f460024c50024450023c50022450021c5002145002045001ec50027440026440025440024c40024440023c40023440020c40020440028430026c30025c30024c30023c30022c3001f430025c20023c20023420022420021c20021420020c2002042001e420026c10025c10024410023c10022410021c1002141002041001fc1001ec1001e410026400025400024400023c00023400021c0002140002040001f40001e400026bf0025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001e3f001d3f00273e0026be00263e0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001e3e00283d00263d00243d0023bd0021bd00213d0020bd001fbd001ebd001cbd0025bc00243c0022bc0021bc001f3c00273b0026bb00253b0024bb00243b0023bb00223b0021bb001d3b001cbb0027ba00253a0024ba0022ba00223a0021ba001fba0027390026b90025b90023b9002139001fb90024b80024380023b80023380021b8002138001fb8001eb8001e380027370026b70024b70024370023370022b70022370020370026b60026360025b60025360024b60024360023b60023360021b60020b60020360026b50025350021b5001eb50020b4001fb4001e340021b100203100214b00244a0021ca0025c70020c7002047001ec60027c40026c4001d44001cc2002740001c3f001d3e0026bd00283c001abc001bbb001e3a001dba001d390026b8001db80023350021350020b5001fb5001e350021b3002132001fb20021310024ca001eca0022c90020c8002647001ec7001dc30027c2002742001f42001c42001cc1001c410027bd001abd001d3a001d38001f35002534001fb30023c7001e43001bc3001d41001c3c00273a001f370024350024b40020b3001eb30020c9001dc4001c3d001cb900254a0020490025c5001abe001cba0025ca00204a001abf001e45001e46001b400025b4001f48001e48002048001dc8001dc9001fc8001fc9002645) (fromWords 223 0x64c70062470061c700654600e4c600634600a2c600e1c600614601244500a3c50062c500e2450061c50161450060450064c400a44400a3c400634400e2440121c401e14400e0c400a04400674300664300e4430163c300a3430122c303a24300e1c300a1430160c3006043009fc30066c20066420324420163c205e2c205e24200a1c200e14200e0c201204200a6410125c100a54102a4c10264410323c104a34103e2c10462410361c101614100a0c100a041005fc1005e41005dc10125c001254003a4c004e44004a3c003e34004a2c004a2400621c00121400420c003e040009ec0009dc0005d4000663f0125bf01653f0364bf04643f0523bf04e33f03e2bf06223f0461bf03a13f0be0bf06e03f00dfbf019f3f009ebf005e3f005dbf005d3f0066be00663e01a5be01653e02a4be03a43e0463be06633e0662be05623e0661be07e13e0820be04e03e019f3e0066bd00663d01a5bd03653d0364bd02643d02a3bd04a33d04e2bd05e23d0521bd04a13d0660bd03a03d019fbd009f3d009ebd0066bc00e63c0125bc01653c01e4bc02643c03e3bc0462bc05623c0661bc04213c0260bc01603c01dfbc009f3c005e3c005cbc00e53b00e4bb01643b0163bb03a33b03e2bb03a23b0661bb03a13b00e0bb01603b009f3b00debb00e53a01a4ba01a43a03a33a0362ba02623a0321ba03e13a0220ba00e03a009fba00df3a005eba00663900e5b900e5390164b901e4390223b902233902e2b90321b903213901e0b9012039011fb9005f3900a6380065b800a5380124b80063b800a3380062b80222380261b800e1380060380066370065b700e5370124b700e4370063b70161b700a1370065b601a53600a4b600623600613600a0b60060360065b500a2460064c2022342009e4001dfbe009e3d04a33c0363ba02a239016438), 27, true)

set_option maxRecDepth 100000 in
def moved221 : List Ant :=
  (packedColony (fromWords 588 0xe4c600ddc10166c001663f015f3f015e3f00dd3c01643d00debb01653c00df3a00e63900e638016139015fb90166b801633800a1c601a0c800244500a2c501234600a1440020c401204501a443001ec0001fbf00223d011f3f01a23e0126bc01203c01a13a00a3370121b70027410062c5005fc301e742005e4101e23f01e5be00de3c01e4bc00e0ba01e5b801e03800623600e33500a5490122c90025440121c501a2c600a2400027c100a1c100203e019d3d001e3c00243900a5b80024b701a53800a5b50123b901233901a3b701a036019fb601a14801e64501e3c70161c900e0450064450061c200663e01e1be01653f00653d015ebe0064bb00673c01e43c005ebc00e73701e1bb01e63701e1b80161b601a1c7009d40009f3e00253b011e410025be00233a0024ba01a2ba01223a0023370020b70121bb00a5360020b5001f3600e3c30162c90062450062c301dec400e3bf0060c300ddbd01e5c00161c40064be01debe00ddbe0064bf00643b00e2bb01e1bf00623c00dfbb01df3900653a0064b800e03601e3b500e0b30024c701a14901a24701a04301a444002641002143019fbd01a3bd011dbb00a1ba002435009fb700a03801e34300e44501614b0061c500604700e54500e1c500e44001e3be00e1c001614500e33a00dcba00613b01643e0163be005fbc0161370165bb0061340164c7012449002643009fc501a6c40021c4011fc4009ebf019f3f011f3e0020bd01253c0024b800213b00a5b40123bc01213700203401a1380022440125b501e3c5015fc800e14100e43e01e2450160430161c601e53f01614100e4be01654100e3b901debd01643f0161bb00e03c00653700e2ba00e5b600e1b10124c50022c101253f009cbf009dc001a1bf00a5bc0022bc01213c01253801a23a00a2b601e5c70163ca01e640005fbb01653b00e0bb01633b01673800634500624300a3c30121c10023c10120c3009dbf009d3e00273b00213d01a14000a6b9011ebd00a0ba00243c019fb9001eb4009eb300e3c4016244015e4300e1ba01e5c2015fc001e5bb015c3c00e5370062be01df3b00e0c1012145002540019db900243a012736009fb80022b800e74300e0c3006241005cc1015fc400e4bd01613a01e5b90166bf001fc3019e3e00273900a7bd0121bd01253701a13b0123be01a4b90022b6001f350064c601e643005f460064ba0065bd00663700e5b401e23500224701a1c30126c2019bbe01263c0124be002740011e3901223c0025b70122bb0125b8009f3a01a03a01a0bb00e2c60163c601df4200e43500603b015fbf005ebb0064bd01a0c301a04101a2c00026bb019fba01263d01a1b70121bf01a53901a03900a0b901e54600684400e33901e3b6015fbd0061c101a4c9001ec10123c0009eb9001fb90021ba0020b1019f390065450162c000df4401e23b00664101e34000624201203f0122be019fc300a2b900a23b0120c1019e4101a1bd00a6bc001f3800213a01a53d00a1390025bf00a0bf00e3460162c2015cc501dfc000e0bd00e3c001e23c01633d01e34100e4c0009bc300a23801273e00283a009ebd009d410125b9009eba00db3b01e3bd01e63e00643a00e1bc00644100a2420126c301a34601234101a0c20022b701a1c200a14201a24100a4b6009d3c01e3c80060ba01e43f01e1390063c201e4b500a245011dbf0124c00122c4019f3c00623f01634400634101df3f00e13e00e6bd00643c00e4bb00e5bd00e33d01a14301a63e0124c300a1c501253600a0b6019fc101a54201a23c01a04001a13d009fbb0060c700633e00e13b01613f0163400163c001e23e0022c301a3c500a03b01263e001eb801a13601a2c201243601e24701e14600e2bd00643701a2430126bd012638011fbc0063c401e03d00653e0163bb01e33e005dc0009ec900203b00a3c9019d3901a34000233b00e33800e1400061bc00e33f01de3f00a0be01a6be0164c400e1c201e14501e4b601e2bf012642001c4201a1bc00a13c01e1c400603e0165c001e0be01a0bc00263b00a2be01e03b0164c00061bd00e4410160be00a6bd009eb8002440019cbc0023b8009e3b0164400160bf00df3300e33b01e3c100e03700e2b601253e00243e0125bc00e13c015f3d01e54000e4c1015f4701233f00223b00a33b00e0bf00623a01ddb801e5b7019f3d01dec000613d0161b200a13e00a1bb019ec001a03f00a43b0025ba01e4bf01e03101604001e4370163b9015eb501e1b60021c701604100a4370023bf0062b900e53b0062bf001ebf0024bd0163b701e3c2006238001d43011f3900a3bf00a33f015e3c0127350123bd01dfc60060c00064bc0121b900a13700dcbc0064c101deba01644201a43f00e6c20120420125c001e2c201e0ca01e03e00dc3a0022c2012144006638009f44006044005ec000a546011eca001f440120be0065c100e03f01dd3f) (fromWords 0 0x0) (fromWords 0 0x0)).ants

end A326169Proof

-- Audited module AntMove221Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_221_0 : ((movedOn checkpoint220.1).drop 0).take 256 = ((moved221).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module AntMove221Part1
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_221_1 : ((movedOn checkpoint220.1).drop 256).take 256 = ((moved221).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module AntMove221Part2
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_221_2 : (movedOn checkpoint220.1).drop 512 = (moved221).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module AntMove221
namespace A326169Proof
open OMA.S_oeis_a326169

private theorem tail_Move_221_1 :
    (movedOn checkpoint220.1).drop 256 = (moved221).drop 256 := by
  apply take_drop_eq 256
  · exact part_Move_221_1
  · simpa only [List.drop_drop] using part_Move_221_2
private theorem tail_Move_221_0 :
    (movedOn checkpoint220.1).drop 0 = (moved221).drop 0 := by
  apply take_drop_eq 256
  · exact part_Move_221_0
  · simpa only [List.drop_drop] using tail_Move_221_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_Move_221 :
    movedOn checkpoint220.1 = moved221 := by
  simpa only [List.drop_zero] using tail_Move_221_0

end A326169Proof

-- Audited module Antants221Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_221_0 : (((stage moved221 checkpoint221.1.black checkpoint220.1.eggs).ants).drop 0).take 256 = ((checkpoint221.1.ants).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antants221Part1
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_221_1 : (((stage moved221 checkpoint221.1.black checkpoint220.1.eggs).ants).drop 256).take 256 = ((checkpoint221.1.ants).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antants221Part2
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_221_2 : ((stage moved221 checkpoint221.1.black checkpoint220.1.eggs).ants).drop 512 = (checkpoint221.1.ants).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antants221
namespace A326169Proof
open OMA.S_oeis_a326169

private theorem tail_ants_221_1 :
    ((stage moved221 checkpoint221.1.black checkpoint220.1.eggs).ants).drop 256 = (checkpoint221.1.ants).drop 256 := by
  apply take_drop_eq 256
  · exact part_ants_221_1
  · simpa only [List.drop_drop] using part_ants_221_2
private theorem tail_ants_221_0 :
    ((stage moved221 checkpoint221.1.black checkpoint220.1.eggs).ants).drop 0 = (checkpoint221.1.ants).drop 0 := by
  apply take_drop_eq 256
  · exact part_ants_221_0
  · simpa only [List.drop_drop] using tail_ants_221_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_221 :
    (stage moved221 checkpoint221.1.black checkpoint220.1.eggs).ants = checkpoint221.1.ants := by
  simpa only [List.drop_zero] using tail_ants_221_0

end A326169Proof

-- Audited module Antblack221Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_black_221_0 : ((flipOccupied checkpoint220.1.black checkpoint220.1.ants).drop 0).take 256 = ((checkpoint221.1.black).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antblack221Part1
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_black_221_1 : (flipOccupied checkpoint220.1.black checkpoint220.1.ants).drop 256 = (checkpoint221.1.black).drop 256 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Antblack221
namespace A326169Proof
open OMA.S_oeis_a326169

private theorem tail_black_221_0 :
    (flipOccupied checkpoint220.1.black checkpoint220.1.ants).drop 0 = (checkpoint221.1.black).drop 0 := by
  apply take_drop_eq 256
  · exact part_black_221_0
  · simpa only [List.drop_drop] using part_black_221_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_221 :
    flipOccupied checkpoint220.1.black checkpoint220.1.ants = checkpoint221.1.black := by
  simpa only [List.drop_zero] using tail_black_221_0

end A326169Proof

-- Audited module Anteggs221Part0
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_eggs_221_0 : ((stage moved221 checkpoint221.1.black checkpoint220.1.eggs).eggs).drop 0 = (checkpoint221.1.eggs).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

end A326169Proof

-- Audited module Anteggs221
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_221 :
    (stage moved221 checkpoint221.1.black checkpoint220.1.eggs).eggs = checkpoint221.1.eggs := by
  simpa only [List.drop_zero] using part_eggs_221_0

end A326169Proof

-- Audited module AntBlock221
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event220 : hasMating checkpoint220.1 = true := by
  have ha : checkpoint220.1.ants[11]? = some (⟨(4, 1), 3, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint220.1.ants[321]? = some (⟨(4, 1), 2, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at221 : audit 221 = checkpoint221 := by
  have hstate : step checkpoint220.1 = checkpoint221.1 := by
    rw [step_eq_stage, check_Move_221, check_black_221]
    exact colony_eq_fields check_ants_221 rfl check_eggs_221
  have hcheck : auditBlock 220 1 checkpoint220 = checkpoint221 := by
    calc
      auditBlock 220 1 checkpoint220 = (step checkpoint220.1, 27, true) :=
        late_audit_of_mate 220 checkpoint220.1 (by decide) event220
      _ = checkpoint221 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 221 = auditBlock 220 1 (audit 220) := (block_eq 220 1).symm
    _ = auditBlock 220 1 checkpoint220 := congrArg (auditBlock 220 1) audit_at220
    _ = checkpoint221 := hcheck

end A326169Proof

-- Audited module AntData222
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint222 : Colony × Nat × Bool :=
  (packedColony (fromWords 629 0x24c70124c6012146012045002443011fc1001dc101263e0125bc001fbc001ebb0124ba001eba0022380021b70021370120b600e2c601614800e44501624700e74300e5c200df420164c300e341015fc300de3f00dfbd01673e015e3e01633d015c3c0163bb01623a00e43700e23600e1b4016036015f3501663b00a446001e4101a64001a5bf011fbf011ebf001dbc0124bd001f3b01a4bc001fba0026b90026b80121b90120390127380123b80061c70160c900e44400e2c401e34500e14300e0c301e04401e442005ec100dfbe00623e01df3e01e23d0166bd01603d01e1390063380161b800674200a245009f4301a6c2001ec101a1bf01a53e001ebc01253c00213a0126380120b800a1b600a2b500654a01e2c800e54301e1c401e2c500e23f0067c20061c200e03d01dd3c005e3d00643a00e5b700e4b601e53700e5b401e3b801633a01e3b601603701dfb501614901a5c501a347012249009fc50024c50022420026be01a13e01a4bf00a4bd019e3e00253b00a6bc01a3bc009e3c00a6b701a13b0126b701a13801223601e1c600dd3f005f3f00e53a01de4000e5bd00633b00e4b90162bb01e23900e3360060b801e1ba00653700e0b4005f3700a3430123490022c5002343011f4400243f00a043001e3d01264001a14400a43e011f3e001e3e00253f0024bb00233b01a13f00a1bc00203b011fb90025ba002538009fb601243500a0330064c801e14801624801e042016445006642006144015fbe0163be015dbc0061bb00e43400dfb600e0370123c300a3c50121cb0022450020c70025c500a14500a3c001a33e00a1400121c50023ba009c3a00a0bb0124be01243e009f3c01a0b701a53b00a0b401a44701644a00664400dfc40166c50061c5015fc500debe015f4001df3d00e0bc01653d00e4b700613c0065b50163bd0161380060350161390062450165b601a34501204800a0c100a3be01a1c5019fc30122460125bf0121c100253e01a4c100a339019e3d01a3bf01223b0020bc00a4b700a23a00a53600a13101e4c40062c201654000dcbe00ddbf0161c00065bd00e2bb01613d01653901623b00e2b501a54701a34a01a5c0009f3b0125bb00213b01a2bb01a6b800a2c500a1c30063c401e1c000e3c00160c400ddbe005d3f00e73a00e13c0161410066ba01debc00e0b900e43b015fba005eb5005eb400a34401a1c4011ec300a13a01a542019f4001263b011cbc0025b700233e011fbb00214101e14400e53f01ddb800643b016737005fb90062b90027c30021430022c1001d41019f4400253d01a0ba01a53901273f005fc4015e3f00e7380067be01e1bc01653801e13a01e3bd01e4b80062b700df340025460126c3001fc600253a00a53d00a5b700a5340122b500e24601e1c20166c301dbbd01663d0164bf00e73f015e3a01623d0065b80162bc0165b900df3901e03901e0ba002346012446019ec200a3b5009fbb01203f009e3b00a43d01e0c201604201e2bf00e6ba015fbb01e63c01e1b601e1be01e53801e03800e0b80125c600a7c40023b901a33601203d00224101e4c800dec001e3bf00deb800dfb800e1b90060b201df3800a4c501a240001fc401a1bb00a5c101a2c00022c201604001e2bd01dfc200e2b800623c0160c2015e420161be00e6bb005f3900613b01e53c00613a00e5be0060c000a2c601a242019c4501204000a03d00a3400122bc01a2bd0123c1002540005bc400e23701e73d00683b005ebe005d4201e5b800deb9001bbb01a33d01a5be00a3ba00a13c0024c100624301e6c20163470163420160c300e2b60161c30061430162420064b700dd3b01244800a03a0124bf01a0b9002442012535006246015dc00164c10162c5015f3d0022bf0123c400a2c1019ebf00a0be00a63d0024bc00a43b00263d0023bd01e14201663f01e4c20061c601e5350060b7015fc201e54101e23b01604101613e00dfba00214700a2be0021bb01a0bf0123c00124400122be00e2c20163c600e03a01e63d00deb701e13501e2c101e43501a1c701a0c600233d0024b701e24201e6bc016639015fbd0024440120bd00a4be01243b0123be009d4000dec800603c00e3c8015d3a01634100633c00a2b800a0c000223c0023bf019dbf0060bf0166bf01254400a14201a0c501a43601a23f01664300dc410161bd00e13b0122440020be01a54001a03e01e0bb00663c0062bf0120bb01a44000223d00a3c101213e0066be005eb900e43f01dcbb00e3b700de3a0124c001213f001fb30023bb01a341009fb700233601653f00e43d01e5bb0021bc019ebd01a4c0002541019ec701634000e23a00e33a00a03f0022ba019d3801263701df3c011f400021bd01a13200613f0061bc01debf01e03e00643c0065bb01a43f019fb10120c001a3b7012439011f3501a1360061c80120c10064380063c000a23900a4bb00233f005ec00064be01a33701a34200a1b8005d44015f3a00e3be00e33e019dbc01673601e3bc01204600a04000a43c0161ba00e136001d3c00a441011f3a01a3c201e43e00274201e0410165c101234201214a019fbe001cba0062c301614500a5b800df430020c4009e4000e54501dec9005f4501e0bd0026410020bf019cbf) (fromWords 267 0x23ca0020ca0024c90024490023c9002149001ec90023c80024c70021c7002147001f470025460022c6002246001fc60025450023450022c5001fc5001cc50028440022c40022440021c4002144001fc4001f44001ec40027430026430024430023430022430021c30021430020c3002043001fc3001d430026c20026420025420024c20024420022c2001fc20027c10027410026410025410024c10023410022c10020c1001dc10026c00025c00024c00022c00022400020c0001fc0001ec0001dc0001d4000263f00253f00243f0023bf00233f00213f00203f001ebf001dbf001cbf00253e0024be00233e00223e001ebe001dbe001bbe00273d0025bd00253d0024bd00233d0022bd00223d00203d001f3d001e3d001dbd001d3d00273c0026bc00263c00253c0024bc0023bc00233c00223c00213c0020bc00203c001fbc001ebc001e3c001d3c001cbc00263b0025bb00233b0022bb00213b0020bb00203b001fbb001f3b001ebb001e3b001dbb001c3b001b3b00283a00263a0025ba00243a0023ba00233a00213a0020ba00203a001f3a001eba001c3a0026390025390024b90024390023390022b90022390021b90020b9002039001f39001eb9001e39001db90027380026380025b80025380022b8002238002038001f380026370025b70025370023b70021b70021370020b7001fb70027360022b6002236002136001fb6001f360027350025b50024b50023b5002235002035002134002034001f34001eb4001f330021b20020b10020cb0025c90022c80022480021c8001fc7002046001ec5002644002843001e420026c1001f4000283d001cbd001d3b001cbb0027ba001e380026b70026b60026360023360026b50025350020b4001fb4001e3400244a0021ca001ec60027c4001d44001cc2001c3f00283c001abc001bbb001e3a001dba002135001fb5001e350021b3002132001fb20021310024ca002647001ec7001dc30027c2001c41001abd001d3a001d38002534001fb300273a001f370024b40020c9001dc4001c3d001cb900254a0020490025c5001abe0025ca00204a001abf001e45001e46001b40001f48001e48002048001dc8001dc9001fc9) (fromWords 237 0x64c800624700a1c700654600644600634600a2c600e2460121c60065c501644500a3c500e2c500e24500a1c501a145005fc50064c400a44400e3c400634400e2440121c40221440120c400a0440067430066430163c300a3430122c303a2430121c300a14301a0c3006043009fc30066c20066420064c20364420163c202234205e2c206224200e1c201214200e0c201204200a6410165c100e54102e4c10264410363c104e3410422c10462410361c101a14100e0c100a041005e410125c001654003a4c004e44004e3c004234004a2c004a2400621c00121400460c0042040009ec000de40009dc0005d4000673f00663f0125bf01a53f0364bf04a43f0563bf04e33f0422bf06623f0461bf03e13f0c20bf07203f00dfbf019f3f009ebf009e3f009dbf005d3f0066be01e5be01a53e02e4be03e43e04e3be06a33e06a2be05623e0661be07e13e0820be04e03e021fbe019f3e005e3e0066bd00e63d01a5bd03a53d03a4bd02643d02e3bd04e33d04e2bd06223d0561bd04a13d0660bd04203d01dfbd009f3d009ebd00de3d00a6bc01263c01653c0224bc02643c03e3bc04a33c0462bc05623c06a1bc04213c0260bc01603c00df3c005ebc005e3c005dbc005d3c005cbc0065bb01253b00e4bb01a43b01a3bb03a33b0422bb03a23b06a1bb03e13b0120bb01603b005fbb009f3b00e53a01a43a0363ba03e33a0362ba02a23a0321ba04213a0220ba00e03a00dfba00df3a005e3a00663900e5b900e5390164b901e4390223b902233902e2b902e2390361b90321390220b9012039015fb9005f390067380066b800a63800a5b800e5380124b80164380063b800a3380062b802a1b800e1380060b80060380066b70066370065b70125370124b700e43700a3b70060b70060370065b601a53600a4b600633600a2360061b600a1360060360065b50062b500a4c600a44300e5bc019fbc009ebb0164ba01e2380121b70061370060b6), 27, true)

set_option maxRecDepth 100000 in
def moved222 : List Ant :=
  (packedColony (fromWords 612 0xe2c601614800e44501624700e74300e5c200df420164c300e341015fc300de3f00dfbd01673e015e3e01633d015c3c0163bb01623a00e43700e23600e1b4016036015f3501663b00a446001e4101a64001a5bf011fbf011ebf001dbc0124bd001f3b01a4bc001fba0026b90026b80121b90120390127380123b80061c70160c900e44400e2c401e34500e14300e0c301e04401e442005ec100dfbe00623e01df3e01e23d0166bd01603d01e1390063380161b800674200a245009f4301a6c2001ec101a1bf01a53e001ebc01253c00213a0126380120b800a1b600a2b500654a01e2c800e54301e1c401e2c500e23f0067c20061c200e03d01dd3c005e3d00643a00e5b700e4b601e53700e5b401e3b801633a01e3b601603701dfb501614901a5c501a347012249009fc50024c50022420026be01a13e01a4bf00a4bd019e3e00253b00a6bc01a3bc009e3c00a6b701a13b0126b701a13801223601e1c600dd3f005f3f00e53a01de4000e5bd00633b00e4b90162bb01e23900e3360060b801e1ba00653700e0b4005f3700a3430123490022c5002343011f4400243f00a043001e3d01264001a14400a43e011f3e001e3e00253f0024bb00233b01a13f00a1bc00203b011fb90025ba002538009fb601243500a0330064c801e14801624801e042016445006642006144015fbe0163be015dbc0061bb00e43400dfb600e0370123c300a3c50121cb0022450020c70025c500a14500a3c001a33e00a1400121c50023ba009c3a00a0bb0124be01243e009f3c01a0b701a53b00a0b401a44701644a00664400dfc40166c50061c5015fc500debe015f4001df3d00e0bc01653d00e4b700613c0065b50163bd0161380060350161390062450165b601a34501204800a0c100a3be01a1c5019fc30122460125bf0121c100253e01a4c100a339019e3d01a3bf01223b0020bc00a4b700a23a00a53600a13101e4c40062c201654000dcbe00ddbf0161c00065bd00e2bb01613d01653901623b00e2b501a54701a34a01a5c0009f3b0125bb00213b01a2bb01a6b800a2c500a1c30063c401e1c000e3c00160c400ddbe005d3f00e73a00e13c0161410066ba01debc00e0b900e43b015fba005eb5005eb400a34401a1c4011ec300a13a01a542019f4001263b011cbc0025b700233e011fbb00214101e14400e53f01ddb800643b016737005fb90062b90027c30021430022c1001d41019f4400253d01a0ba01a53901273f005fc4015e3f00e7380067be01e1bc01653801e13a01e3bd01e4b80062b700df340025460126c3001fc600253a00a53d00a5b700a5340122b500e24601e1c20166c301dbbd01663d0164bf00e73f015e3a01623d0065b80162bc0165b900df3901e03901e0ba002346012446019ec200a3b5009fbb01203f009e3b00a43d01e0c201604201e2bf00e6ba015fbb01e63c01e1b601e1be01e53801e03800e0b80125c600a7c40023b901a33601203d00224101e4c800dec001e3bf00deb800dfb800e1b90060b201df3800a4c501a240001fc401a1bb00a5c101a2c00022c201604001e2bd01dfc200e2b800623c0160c2015e420161be00e6bb005f3900613b01e53c00613a00e5be0060c000a2c601a242019c4501204000a03d00a3400122bc01a2bd0123c1002540005bc400e23701e73d00683b005ebe005d4201e5b800deb9001bbb01a33d01a5be00a3ba00a13c0024c100624301e6c20163470163420160c300e2b60161c30061430162420064b700dd3b01244800a03a0124bf01a0b9002442012535006246015dc00164c10162c5015f3d0022bf0123c400a2c1019ebf00a0be00a63d0024bc00a43b00263d0023bd01e14201663f01e4c20061c601e5350060b7015fc201e54101e23b01604101613e00dfba00214700a2be0021bb01a0bf0123c00124400122be00e2c20163c600e03a01e63d00deb701e13501e2c101e43501a1c701a0c600233d0024b701e24201e6bc016639015fbd0024440120bd00a4be01243b0123be009d4000dec800603c00e3c8015d3a01634100633c00a2b800a0c000223c0023bf019dbf0060bf0166bf01254400a14201a0c501a43601a23f01664300dc410161bd00e13b0122440020be01a54001a03e01e0bb00663c0062bf0120bb01a44000223d00a3c101213e0066be005eb900e43f01dcbb00e3b700de3a0124c001213f001fb30023bb01a341009fb700233601653f00e43d01e5bb0021bc019ebd01a4c0002541019ec701634000e23a00e33a00a03f0022ba019d3801263701df3c011f400021bd01a13200613f0061bc01debf01e03e00643c0065bb01a43f019fb10120c001a3b7012439011f3501a1360061c80120c10064380063c000a23900a4bb00233f005ec00064be01a33701a34200a1b8005d44015f3a00e3be00e33e019dbc01673601e3bc01204600a04000a43c0161ba00e136001d3c00a441011f3a01a3c201e43e00274201e0410165c101234201214a019fbe001cba0062c301614500a5b800df430020c4009e4000e54501dec9005f4501e0bd0026410020bf019cbf) (fromWords 0 0x0) (fromWords 0 0x0)).ants

end A326169Proof

-- Audited module AntMove222
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_222_0 : ((movedOn checkpoint221.1).drop 0).take 256 = ((moved222).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_222_1 : ((movedOn checkpoint221.1).drop 256).take 256 = ((moved222).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_222_2 : (movedOn checkpoint221.1).drop 512 = (moved222).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

private theorem tail_Move_222_1 :
    (movedOn checkpoint221.1).drop 256 = (moved222).drop 256 := by
  apply take_drop_eq 256
  · exact part_Move_222_1
  · simpa only [List.drop_drop] using part_Move_222_2
private theorem tail_Move_222_0 :
    (movedOn checkpoint221.1).drop 0 = (moved222).drop 0 := by
  apply take_drop_eq 256
  · exact part_Move_222_0
  · simpa only [List.drop_drop] using tail_Move_222_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_Move_222 :
    movedOn checkpoint221.1 = moved222 := by
  simpa only [List.drop_zero] using tail_Move_222_0

end A326169Proof

-- Audited module Antants222
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_222_0 : (((stage moved222 checkpoint222.1.black checkpoint221.1.eggs).ants).drop 0).take 256 = ((checkpoint222.1.ants).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_222_1 : (((stage moved222 checkpoint222.1.black checkpoint221.1.eggs).ants).drop 256).take 256 = ((checkpoint222.1.ants).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_222_2 : ((stage moved222 checkpoint222.1.black checkpoint221.1.eggs).ants).drop 512 = (checkpoint222.1.ants).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

private theorem tail_ants_222_1 :
    ((stage moved222 checkpoint222.1.black checkpoint221.1.eggs).ants).drop 256 = (checkpoint222.1.ants).drop 256 := by
  apply take_drop_eq 256
  · exact part_ants_222_1
  · simpa only [List.drop_drop] using part_ants_222_2
private theorem tail_ants_222_0 :
    ((stage moved222 checkpoint222.1.black checkpoint221.1.eggs).ants).drop 0 = (checkpoint222.1.ants).drop 0 := by
  apply take_drop_eq 256
  · exact part_ants_222_0
  · simpa only [List.drop_drop] using tail_ants_222_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_222 :
    (stage moved222 checkpoint222.1.black checkpoint221.1.eggs).ants = checkpoint222.1.ants := by
  simpa only [List.drop_zero] using tail_ants_222_0

end A326169Proof

-- Audited module Antblack222
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_black_222_0 : (flipOccupied checkpoint221.1.black checkpoint221.1.ants).drop 0 = (checkpoint222.1.black).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_222 :
    flipOccupied checkpoint221.1.black checkpoint221.1.ants = checkpoint222.1.black := by
  simpa only [List.drop_zero] using part_black_222_0

end A326169Proof

-- Audited module Anteggs222
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_eggs_222_0 : ((stage moved222 checkpoint222.1.black checkpoint221.1.eggs).eggs).drop 0 = (checkpoint222.1.eggs).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_222 :
    (stage moved222 checkpoint222.1.black checkpoint221.1.eggs).eggs = checkpoint222.1.eggs := by
  simpa only [List.drop_zero] using part_eggs_222_0

end A326169Proof

-- Audited module AntBlock222
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event221 : hasMating checkpoint221.1 = true := by
  have ha : checkpoint221.1.ants[3]? = some (⟨(-2, 1), 0, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint221.1.ants[116]? = some (⟨(-2, 1), 2, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at222 : audit 222 = checkpoint222 := by
  have hstate : step checkpoint221.1 = checkpoint222.1 := by
    rw [step_eq_stage, check_Move_222, check_black_222]
    exact colony_eq_fields check_ants_222 rfl check_eggs_222
  have hcheck : auditBlock 221 1 checkpoint221 = checkpoint222 := by
    calc
      auditBlock 221 1 checkpoint221 = (step checkpoint221.1, 27, true) :=
        late_audit_of_mate 221 checkpoint221.1 (by decide) event221
      _ = checkpoint222 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 222 = auditBlock 221 1 (audit 221) := (block_eq 221 1).symm
    _ = auditBlock 221 1 checkpoint221 := congrArg (auditBlock 221 1) audit_at221
    _ = checkpoint222 := hcheck

end A326169Proof

-- Audited module AntData223
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint223 : Colony × Nat × Bool :=
  (packedColony (fromWords 650 0x24c80125c50024440023c30021c10021c0011d4000273f001fbf001dbc0125bb011e3a0126390124b90127380023380123b70020370020360125b50022b500e4c60164c701614701604600e442015fc200ddc001663f0165bd00dfbb00deba0164bb00deb900e23700e1b600e1360160b700a24601a0c80024c501a1c700a6c3002642001fc201a44300a2c1012043001ebf00203d01a6be019dbe0123bd019bbc01a33b01a1ba0024b700a1b6002234019fb6019eb50126bb00e445005e4201e63f01e5be015fc001debe005dbd01e4bc00df3a0164bd005fbb0066ba0066b901e1b801e03801e7370163b90022470121490024c400a24401a2c500a0c300a0430120c401a3c2009e4100203e0022be011fbe01a1bd01a63d0120bd0121b900a2b801a13800a6c200e24400df420166c3005ec201e1be01653f00debb01e53b00e13901e6370160b900e1b500e2b40025ca01a2480025c301a14401a2450022bf00284200a142009fbd019cbc001ebd0024ba00a53700253601a4b70026340124380123ba012436019fb7019f350121c90165c601e34601624a005fc60064c60062430066bf01e13d01e4be0064be01de3d00653c0066bd0163bd005e3d0066b801613c01e6b601e13701e235012246001dbf009ebf0025ba011ec000a53d0023bb00a43901233b01a1b900a2b600a03801223a0025b700a034001fb700634401634a00e2c400e34201df4300e43e00604400de3c01664101614500e43d015f3f005e3f00e53e0064bc00e33a01614000e1bb00e03a015fba00e5b900e537005fb701643600e03200a4480121c80122c80120c201a3c50026c20021c4019f3e01a33e019d3c00a13b0024b4009f360020b70163c400e3c40161cc0062460060c800e5c400e14400e3bf01633f00e13f0161c600e3b9005c3b0060bc01e4bd01643f00df3b0160b801e53a0060b501e4460124ca0026c4009f4401a64500a145012045009e3e011fc0019ebd00a03c0125bd0025370021bc00263501a33d01a0b80020b501a0b900a1c501a53601634601e0470060c200e3bd01e1c4015fc401e2450165c00161c200e53d0164c200633a015e3e0163c001623c00e0bb00e4b600e23900e53500613201254400234201a4c0001d3e009d3f01a14000263d00a23b01a0bd0125b901a1bb00233501e54601e3490165c1005f3c01e5ba00e13a0162bc01e6b70062c60061c400a34401224000244001a044009d3e009cbf00a6ba00a0bc01a0c100a63a019e3c00a0390024bb019f3a009e35001f3400e3430161c5015ec400613b016543015f4101e63a01dcbb00e5b600e33d01dfba00614201a0c400a4bf011e3800a3bb01a6b7009f390023390067c400e14200e2c0005d42015f4500e53c0160bb01653a016740002044019dbf00a6b800a73e01223c0125b801a0ba01243d01253800a237009eb400e5450166c400dfc500653b00653e0065b80065350162b600a1c601224201a643011c3d01a5bd01a43f0027bf011eba0122bd00263801a23c01a539009eb9019fb901a03a00634701644701dec10063b6005fbc01e03e005e3c00e43c012142019fc201233f00273a01203b01a5bc01223601223e01a4b8019fb80021380165c70067c50063ba01633701e03c006242012548009e4001a33f001f3800203800a13900a032019eb800e4c401624100dfc301e1ba00e5c00162c100e2c1019fc001a23d019f4200a2380022bc01a042011ec201a13e00273b001fb90021bb01a4bc0021ba00263e0021400062c701e24101dc4401604100603e00e33f0162bd0162be0163c2006541009b440022b701a6bd00a7bb001f3e009cc201a538009e3900dbba01633e01e5bd0063bb00613d00e4c00022c301a64201a2c701a2c201214300a2360122430021c301a1c200a437009cbb01644900603b0164c00160ba00e44101e5340022c6011e40012541012345011fbd0062c00163c50062c2015ec000e0bd00e63c00e4bb00e43a00663e0063be0121c20126bf01a44200a14601a4b500213701204201a4c10122bb019fc101a0be00203a00e14600e2bd0061bc01e0be0163c10164410162bf00a24201a346009fba0126bd001f3701a0b501a2410124b50161c801e0c500e33c0064b80122c201a63c0126b9019f3d0064450160be0064bf01643c0163bf005d41001f480020bc00a348011dba0123c10023bc0062b90060c100e23b00e3be015dc000a03f01a63f01654500e14101e0c401e43501e23e0126c3009bc101a13d00a0bb01e2430060bf01e53f01e03d01a03b0026bc00a23f01e0ba01e43f00e23c00e3c001613f00a63e001f3900a3bf019c3b00a337009dba01e4bf01e13e00dfb20063bc016342005fb800e3350125bf0024bd01a53b0061bd01debc0164c100e540015ec801a2c00022ba00a2ba0060400062bb015d3901e636011fbc01df3f0061be0161330021bf00a13c019e3f0120be00a3bc00263b01644001dfb001e0bf0163b801e438015f3601613700224801e0c000a3b800a34000623a00e4ba00e33e001f4000253e01e33601e34100e1b7001dc4011fba00243e00a2be01ddbb0127b601a33c01e04500e03f00e43b01a13a00a0b600dd3b00e44001df3901e3c10124be0067430120c101a54101634301614b01dfbd005cbb00a24301a0c50065b9001fc30060c500de3f00a4c5019e49009ec501213d00e6400060c0015cc0) (fromWords 264 0x21cb00234a00214a0023490022490024c8002448002148001ec80025470024470023470022470020c70025c60024c60024460023c60023460021c60021460020c60026c50024c50024450023c50022450021c50021450020c5002045001f45001c450025440024c40024440023c40023440020c4002044001bc40027c30026c30025430024c30023c30022c3001f43001ec30027420025c20023c20023420022420021c20021420020c2002042001f42001ec2001d420025c10024410023c10022410021c1002141002041001fc1001ec1001e41001d410026400025400024400023c00023400021c0002140002040001e4000273f0026bf0025bf0024bf0022bf00223f0021bf0020bf001fbf001f3f001e3f001d3f0027be00273e0026be00263e0025be00243e0023be0022be0021be00213e0020be00203e001fbe001f3e001e3e001cbe0026bd00263d00243d0023bd0021bd00213d0020bd001fbd001ebd001bbd0025bc00243c0022bc0021bc001f3c001dbc001c3c00283b0026bb00253b0024bb00243b0023bb00223b0021bb0026ba00253a0024ba0022ba00223a0021ba001fba001cba0026b90025b90023b9002139001fb90026b80024b80024380023b80023380021b80021380020b8001fb8001eb8001db80027370024b70024370023370022b7002237002037001eb70025b60025360024b60024360023b60021b60020b60020360024350022b5001f35001eb50025b40024340021b40020330020b2001fb10023ca0020ca0024c90024490023c9001f47001cc5002844001ec4001d430027c10027410026c0001fc0001bbe001dbd001d3d00273c001dbb001c3b001b3b00283a00263a001e39001db9001f360027350024b5002235002134002034001f330021b20020b10020cb0025c9001fc7001ec50028430026c100283d001cbd0027ba001e380026b60026360026b5001fb4001e340021ca001ec6001cc2001c3f00283c001abc001dba001e350021b3001fb20024ca002647001dc3001abd0024b4001dc4001c3d001cb9002049001abe0025ca00204a001abf001e45001e46001b40001f48001e48001dc8001dc9001fc9) (fromWords 248 0x62480060c80062c700624700a1c700654600a4c600644600634600a2c60122460161c600654501644500a3c500e2c500e24500e1c501e1450060c5005fc50066c40064c40123c400634400e2440161c40261440120c400e0440067430066c300664300a44300e3430122c30422430121c300a14301a0c300a043009fc30066c200a6420064c203a4420163c20263420622c206624200e1c20161420120c2012042005fc2005f42005ec200a6410165c101254102e4c102a4410363c104e3410462c104624101a1410120c100a041005e410165c001654003e4c00524400523c004234004e2c004a24001614004a0c0042040009ec0011e4000ddc00066bf00663f0125bf01a53f03a4bf04a43f05a3bf05233f0462bf06623f0461bf04213f0c60bf07203f019f3f009ebf00de3f00ddbf005d3f0066be01e5be01a53e0324be03e43e04e3be06e33e06e2be05623e06a1be07e13e0820be05203e021fbe01df3e009e3e00a6bd01263d01a5bd03a53d03e4bd02a43d0323bd05233d0522bd06223d05a1bd04e13d06a0bd04603d021fbd009f3d00debd011e3d00a6bc01663c00e5bc01653c0264bc02a43c03e3bc04e33c04a2bc05a23c06a1bc04613c0260bc01a03c01dfbc00df3c005ebc009e3c005d3c005cbc01653b0124bb01a43b01a3bb03a33b0462bb03a23b06e1bb03e13b0160bb01a03b005fbb009f3b009ebb005cbb005c3b00663a0065ba00e53a0164ba01a43a03a3ba03e33a0362ba02e23a0361ba04613a0220ba01203a011fba011f3a005eba005dba0066b90125b900e53901e4390263b902233902e2b902e2390361b90321390220b9012039019fb9009f390066b800a63800e5b800e5380164b801643800a3b80062b801e23802a1b80121380060b800a038005fb80066b70066370065b70125370164b700e4370063370121b700a13700a0b7005fb70065b601e53600a4b60063360062b600e2360061b600a1360060b6005f360060b50064440123c30321c105e1c0009fbf0124b90063380063b7), 27, true)

set_option maxRecDepth 100000 in
def moved223 : List Ant :=
  (packedColony (fromWords 629 0xe4c60164c701614701604600e442015fc200ddc001663f0165bd00dfbb00deba0164bb00deb900e23700e1b600e1360160b700a24601a0c80024c501a1c700a6c3002642001fc201a44300a2c1012043001ebf00203d01a6be019dbe0123bd019bbc01a33b01a1ba0024b700a1b6002234019fb6019eb50126bb00e445005e4201e63f01e5be015fc001debe005dbd01e4bc00df3a0164bd005fbb0066ba0066b901e1b801e03801e7370163b90022470121490024c400a24401a2c500a0c300a0430120c401a3c2009e4100203e0022be011fbe01a1bd01a63d0120bd0121b900a2b801a13800a6c200e24400df420166c3005ec201e1be01653f00debb01e53b00e13901e6370160b900e1b500e2b40025ca01a2480025c301a14401a2450022bf00284200a142009fbd019cbc001ebd0024ba00a53700253601a4b70026340124380123ba012436019fb7019f350121c90165c601e34601624a005fc60064c60062430066bf01e13d01e4be0064be01de3d00653c0066bd0163bd005e3d0066b801613c01e6b601e13701e235012246001dbf009ebf0025ba011ec000a53d0023bb00a43901233b01a1b900a2b600a03801223a0025b700a034001fb700634401634a00e2c400e34201df4300e43e00604400de3c01664101614500e43d015f3f005e3f00e53e0064bc00e33a01614000e1bb00e03a015fba00e5b900e537005fb701643600e03200a4480121c80122c80120c201a3c50026c20021c4019f3e01a33e019d3c00a13b0024b4009f360020b70163c400e3c40161cc0062460060c800e5c400e14400e3bf01633f00e13f0161c600e3b9005c3b0060bc01e4bd01643f00df3b0160b801e53a0060b501e4460124ca0026c4009f4401a64500a145012045009e3e011fc0019ebd00a03c0125bd0025370021bc00263501a33d01a0b80020b501a0b900a1c501a53601634601e0470060c200e3bd01e1c4015fc401e2450165c00161c200e53d0164c200633a015e3e0163c001623c00e0bb00e4b600e23900e53500613201254400234201a4c0001d3e009d3f01a14000263d00a23b01a0bd0125b901a1bb00233501e54601e3490165c1005f3c01e5ba00e13a0162bc01e6b70062c60061c400a34401224000244001a044009d3e009cbf00a6ba00a0bc01a0c100a63a019e3c00a0390024bb019f3a009e35001f3400e3430161c5015ec400613b016543015f4101e63a01dcbb00e5b600e33d01dfba00614201a0c400a4bf011e3800a3bb01a6b7009f390023390067c400e14200e2c0005d42015f4500e53c0160bb01653a016740002044019dbf00a6b800a73e01223c0125b801a0ba01243d01253800a237009eb400e5450166c400dfc500653b00653e0065b80065350162b600a1c601224201a643011c3d01a5bd01a43f0027bf011eba0122bd00263801a23c01a539009eb9019fb901a03a00634701644701dec10063b6005fbc01e03e005e3c00e43c012142019fc201233f00273a01203b01a5bc01223601223e01a4b8019fb80021380165c70067c50063ba01633701e03c006242012548009e4001a33f001f3800203800a13900a032019eb800e4c401624100dfc301e1ba00e5c00162c100e2c1019fc001a23d019f4200a2380022bc01a042011ec201a13e00273b001fb90021bb01a4bc0021ba00263e0021400062c701e24101dc4401604100603e00e33f0162bd0162be0163c2006541009b440022b701a6bd00a7bb001f3e009cc201a538009e3900dbba01633e01e5bd0063bb00613d00e4c00022c301a64201a2c701a2c201214300a2360122430021c301a1c200a437009cbb01644900603b0164c00160ba00e44101e5340022c6011e40012541012345011fbd0062c00163c50062c2015ec000e0bd00e63c00e4bb00e43a00663e0063be0121c20126bf01a44200a14601a4b500213701204201a4c10122bb019fc101a0be00203a00e14600e2bd0061bc01e0be0163c10164410162bf00a24201a346009fba0126bd001f3701a0b501a2410124b50161c801e0c500e33c0064b80122c201a63c0126b9019f3d0064450160be0064bf01643c0163bf005d41001f480020bc00a348011dba0123c10023bc0062b90060c100e23b00e3be015dc000a03f01a63f01654500e14101e0c401e43501e23e0126c3009bc101a13d00a0bb01e2430060bf01e53f01e03d01a03b0026bc00a23f01e0ba01e43f00e23c00e3c001613f00a63e001f3900a3bf019c3b00a337009dba01e4bf01e13e00dfb20063bc016342005fb800e3350125bf0024bd01a53b0061bd01debc0164c100e540015ec801a2c00022ba00a2ba0060400062bb015d3901e636011fbc01df3f0061be0161330021bf00a13c019e3f0120be00a3bc00263b01644001dfb001e0bf0163b801e438015f3601613700224801e0c000a3b800a34000623a00e4ba00e33e001f4000253e01e33601e34100e1b7001dc4011fba00243e00a2be01ddbb0127b601a33c01e04500e03f00e43b01a13a00a0b600dd3b00e44001df3901e3c10124be0067430120c101a54101634301614b01dfbd005cbb00a24301a0c50065b9001fc30060c500de3f00a4c5019e49009ec501213d00e6400060c0015cc0) (fromWords 0 0x0) (fromWords 0 0x0)).ants

end A326169Proof

-- Audited module AntMove223
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_223_0 : ((movedOn checkpoint222.1).drop 0).take 256 = ((moved223).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_223_1 : ((movedOn checkpoint222.1).drop 256).take 256 = ((moved223).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_223_2 : (movedOn checkpoint222.1).drop 512 = (moved223).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

private theorem tail_Move_223_1 :
    (movedOn checkpoint222.1).drop 256 = (moved223).drop 256 := by
  apply take_drop_eq 256
  · exact part_Move_223_1
  · simpa only [List.drop_drop] using part_Move_223_2
private theorem tail_Move_223_0 :
    (movedOn checkpoint222.1).drop 0 = (moved223).drop 0 := by
  apply take_drop_eq 256
  · exact part_Move_223_0
  · simpa only [List.drop_drop] using tail_Move_223_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_Move_223 :
    movedOn checkpoint222.1 = moved223 := by
  simpa only [List.drop_zero] using tail_Move_223_0

end A326169Proof

-- Audited module Antants223
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_223_0 : (((stage moved223 checkpoint223.1.black checkpoint222.1.eggs).ants).drop 0).take 256 = ((checkpoint223.1.ants).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_223_1 : (((stage moved223 checkpoint223.1.black checkpoint222.1.eggs).ants).drop 256).take 256 = ((checkpoint223.1.ants).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_223_2 : ((stage moved223 checkpoint223.1.black checkpoint222.1.eggs).ants).drop 512 = (checkpoint223.1.ants).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

private theorem tail_ants_223_1 :
    ((stage moved223 checkpoint223.1.black checkpoint222.1.eggs).ants).drop 256 = (checkpoint223.1.ants).drop 256 := by
  apply take_drop_eq 256
  · exact part_ants_223_1
  · simpa only [List.drop_drop] using part_ants_223_2
private theorem tail_ants_223_0 :
    ((stage moved223 checkpoint223.1.black checkpoint222.1.eggs).ants).drop 0 = (checkpoint223.1.ants).drop 0 := by
  apply take_drop_eq 256
  · exact part_ants_223_0
  · simpa only [List.drop_drop] using tail_ants_223_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_223 :
    (stage moved223 checkpoint223.1.black checkpoint222.1.eggs).ants = checkpoint223.1.ants := by
  simpa only [List.drop_zero] using tail_ants_223_0

end A326169Proof

-- Audited module Antblack223
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_black_223_0 : (flipOccupied checkpoint222.1.black checkpoint222.1.ants).drop 0 = (checkpoint223.1.black).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_223 :
    flipOccupied checkpoint222.1.black checkpoint222.1.ants = checkpoint223.1.black := by
  simpa only [List.drop_zero] using part_black_223_0

end A326169Proof

-- Audited module Anteggs223
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_eggs_223_0 : ((stage moved223 checkpoint223.1.black checkpoint222.1.eggs).eggs).drop 0 = (checkpoint223.1.eggs).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_223 :
    (stage moved223 checkpoint223.1.black checkpoint222.1.eggs).eggs = checkpoint223.1.eggs := by
  simpa only [List.drop_zero] using part_eggs_223_0

end A326169Proof

-- Audited module AntBlock223
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event222 : hasMating checkpoint222.1 = true := by
  have ha : checkpoint222.1.ants[11]? = some (⟨(5, 2), 1, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint222.1.ants[434]? = some (⟨(5, 2), 2, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at223 : audit 223 = checkpoint223 := by
  have hstate : step checkpoint222.1 = checkpoint223.1 := by
    rw [step_eq_stage, check_Move_223, check_black_223]
    exact colony_eq_fields check_ants_223 rfl check_eggs_223
  have hcheck : auditBlock 222 1 checkpoint222 = checkpoint223 := by
    calc
      auditBlock 222 1 checkpoint222 = (step checkpoint222.1, 27, true) :=
        late_audit_of_mate 222 checkpoint222.1 (by decide) event222
      _ = checkpoint223 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 223 = auditBlock 222 1 (audit 222) := (block_eq 222 1).symm
    _ = auditBlock 222 1 checkpoint222 := congrArg (auditBlock 222 1) audit_at222
    _ = checkpoint223 := hcheck

end A326169Proof

-- Audited module AntData224
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkpoint224 : Colony × Nat × Bool :=
  (packedColony (fromWords 673 0x22480020c80025450022c5002343012342002541011e3e0024bd01213d001e3c001d3c001cbc01253a01223a001eba011dba0026380022b80026370124b7001fb70020b500e4c70165c600e44300e3c200e1c000e1bf015d4100e73e00dfbe00ddbb0165bc015e3b01663a0164ba01673900e3370163b800e03600e0350165b600e2b400a44601a44701a0c7019fc60024c2019f42001e4001a5bf01a53d00203b001f3a01253b001f3900a1b700a1360021b601a03700e24501e0c700e4c401e1c60066c4006643005fc301e44200e2c0016044005ec000603e0166bf01ddbd01e3bc01dbbb01e33a0161bb00e4b60061b700623501dfb5015eb601e6ba00a3c5009dc20126bf01a53e012040011f3e001e3d01253c001fba01a43d009f3b00273a00273901a1380120b801a6b701243900e24601614a00e4c300e24301e2c400e0c200e04201e0c30163c3005e4200e03d00e2bd01dfbd0161be01663e01e0bc0161ba00e2b701613900e6c10022c4009ec2012743001f4201a13e01a4bf001f3b01a4bb00a0b90126b701a03900223500233400e5c901e2470065c401e14301624600e2be006843006143005fbe01dcbb00debc00e4b900e53600e5350164b800663501e4370163bb01e43501dfb6015f360161ca01264601a2c601a1ca009f4600254600a1c300273f01a0bd01253e00a43e011ebd00a4bc00273d01243d009dbd00273801a0bc01a6360121b701a1b5016247005dc000debe0065bb015ec100e53c00e3ba00e43801633c01e1b800e2b500e03701e2390065b8006035005fb80023c40123ca00234400a2c2019ec300a3be0020c4001ebc01a5c10121c500a3bd011fbf001ebf0025be00a43c0023ba0121c000a13b0020ba01203a00a5390025b7009f370124b60020b20064490161c90162c901e0c10163c60066c30061c5015f3f01e33d01dd3b00e13a00e4b3005f370060b801244400a34401a14c00a1c600a0480026440021c400243f01a2bf0021bf01224600a339001cbb00a03c01253d01a3bf001fbb01213801a4ba00a03501a3c601e4c90066c500df4301e64400614601e044005e3f01dfbf015ebe00e03b0165be00653800e1bb00663601e33c0160b90060b601e0b80061c60165370123c60120c700214200a33d012244019f4401a1c501a5400122420025bd01a44200a2ba011ebe01244001a1bc00213b00a4360022b90025b500a0b201e54300e34101e4bf005d3f005d4001614100e63c00623c0160be01e5b80161bc0063360125c601a2c9012641001fbc01263a0021ba01233c01273700a24600a14400634501624100e43f01604500dd3d00dcbe0066bb00e0bb01e0c000663b01de3b00e03800e4ba01df39005e36005f350023c3012245011f4400a0bb0125c3019ec101a5ba011d3b00a5360023bd019f3a0021c20160c50064c001de370063bc01e6b600df3800633a00a74400a0c2002340001dc2011fc50025bc01a03b0125ba01a6c000e04301ddbe0066b900673f01623d0165b901e0b901e43c01653900623800deb30025c501a6440020450025bb00a4be00a53800a4b501a2360061c701e24101e64201dc3c01e5bc01e43e0067c0015ebb0162be00663901e23b01e53800deb8015fba01e0390023c70124c7019e41002436009f3c019fbe009dbc00a3bc01e14101dfc101634000673b01603c0165bd01623701623f0164b9015fb900e13701a54700a74500a33a0123b70120bc0022c2016549005e4101e33e005f3900603900613a00e031015eb900a4440122c100204301a13a00264001a241002341015fc101e23c015f4300e23700e2bb01604301dec101613f00673c00dfb800e1ba01e4bb00e1b900e63d00e13f00a24701a1c1011cc40120c10020be0023bf01a23d01233e01244200a4c100db4300e2b60166be00e7ba00df3d005cc301e537005e3a001c3a01a2be01263d00243b0021bd00254000e2c201e64101e2c601e2c101614400e2350162440061c40161c300643800dcba0124c9009fbb01a44001a03a00a3c10125b40062c701de3f01654201634601dfbc00a24001244500a242019e4000a03d0026bc00a43b0024ba0026be00243e01e1c101e6be01e4410061470164b600613801e04101e4c00162bc015fc20160bf00603b00a0c600233d00223c01a03e0124410124c101233f006243016347005fbb01e6bc005f3801e0b401624201e4b401a14801a0450023bc0025380162c301e63b01e6b801df3c0024c501213e00253f0124bc01a33f001dc100df470060bd00e34701ddb901e3c00063bd00a23900a04100a1bb00a33e019d4000e03e01e63e01a4c500a0c101a04401a3b50122be01e6c200dbc001613e00e0ba0122c300213f0125bf0120bd01e03a0066bd00624001213a0124bf0022bc00a34001a0bf00663f005f3a00e3be015c3c006338005dbb01a43f01a0be009f3200a33c0123c20020380023b501e5be0064be01653c00223d011f3c01a44100a4c0011f4801e2bf00e2b90062bb0020c000a23b019cb901a5b6015fbd019ebf00223e01a0b300e1be00e13b015e4001e0bd00e3bb00663c0124c001203001a03f01243801a3b8011fb601a0b70062490121400063b90063410022ba00a43a0023be005f4100653f0123b60123c100223700ddc301dfb900e43d0062bf019d3b0167b701e33b019fc50020bf00a3bb01e1390060b7001dbb00a3c0011fb901a3410164bf00a6c30160c201e54001a2c301a0cb019f3d009c3b00e2420160c6002639005fc4002145009dbf0064c601de48005ec601e13c00a5c000a040019c40) (fromWords 285 0x21cc00214b00224a0021c9002149001e490025480023480022c80022480021c80020c80025c70024c70022c70021c70021470020470025460022c6002246002046001fc60027c50026450025c50025450023450022c5001fc50027c40026c40025c40022c40022440021c4002144001fc4001f44001c44001b440027430026430025c30024430023430022430021c30021430020c3002043001fc30028420026c20026420024c20024420022c2001fc2001e420026410025410024c10023410022c10020c1001f41001bc10027400025c00024c00022c00022400020c0001f40001ec0001dc0001d40001cc00027bf00263f00253f00243f0023bf00233f00213f00203f001ebf001dbf001cbf00253e0024be00233e00223e001ebe001dbe001d3e0025bd00253d0024bd00233d0022bd00223d00203d001f3d001e3d0026bc00263c00253c0024bc0023bc00233c00223c00213c0020bc00203c001fbc001ebc001e3c001d3c001cbc001bbc0027bb00273b00263b0025bb00233b0022bb00213b0020bb00203b001fbb001f3b001ebb001d3b001cbb00273a0025ba00243a0023ba00233a00213a0020ba00203a001f3a001eba001e3a001bba0026390025390024b90024390023390022b90022390021b90020b9002039001f39001eb9001d390027380026380025b80025380022b8002238002038001f380026b70026370025b70025370023b70021b70021370020b7001fb7001f370027b60023360022b6002236002136001fb60026350025b50025350023350021b50020b50026340025340022b4002234001f34001eb4002133002132002032001fb00021cb00214a0022490021480025470020c70023c60020c60026c5001c45001bc40027c30024c3001ec30027420025c20027be001cbe001bbd001c3c00283b001cba001db8001eb70025b40024340021b40020330020b2001fb10023ca0020ca0024c90023c9001f47001cc5002844001d430027c10027410026c0001bbe001d3d00273c001b3b00283a001db9002735002134001f330021b20020b10020cb0025c9001fc70028430026c100283d001cbd0027ba0026b5001fb4001e340021ca001ec6001c3f00283c001abc0021b3002647001dc3001abd001cb9002049001abe00204a001abf001e45001e46001b40001e48001dc8001dc9001fc9) (fromWords 254 0x64c70063470062c700a24700a1c700654600a4c600644600634600a2c601a24601a1c60060c60064c501644500a3c50122450121c501e1450060c5006045005fc50066c40066440064c400a4440123c40063440062c400e2440161c402a1440120c400e0440067430066c300664300a4430163c30122c30422430161c300e14301a0c300e043009fc3005f430066c200a6420064c203a44201a3c20622c206e24200e1c20161420160c2012042005fc2009f42005ec200a6410165c10324c102a44103a3c10523410462c10462410321c101a1410160c100e041009e410165c001a5400464c00524400563c004634004e2c004a2400621c001614004e0c0046040009ec0015e4000ddc0005d400066bf00663f0125bf01a53f03a4bf04e43f05e3bf05233f04a2bf06623f0461bf04613f0ca0bf07203f009fbf019f3f00debf011e3f00ddbf005d3f00a6be0225be01a53e0324be04243e04e3be07233e0722be05623e06e1be07e13e0860be05603e025fbe01df3e005ebe00a6bd01663d01e5bd03a53d02e43d0323bd05633d0522bd06623d05a1bd06e0bd04603d021fbd00df3d00debd011e3d005dbd00e6bc01663c0125bc01a53c02a4bc02e43c0423bc05233c04e2bc05e23c06a1bc04613c0260bc01e03c021fbc011f3c005ebc00663b01653b0124bb01a43b01e3bb03a33b0462bb03e23b0721bb03e13b0160bb01e03b005fbb009f3b009ebb009cbb005c3b00663a0065ba01e4ba01a43a03a3ba04233a0362ba03a1ba04e13a0220ba01203a015fba015f3a0067390066b90125b90125390164b901e4390263b902233902e2b90322390361b90321390260b9016039019fb900df390066b80125b80125380164b801a43800a3b800633801e23802a1b801613800a0b800a038005fb80066b70065b701253700e4370063b70063370062370161b700a13700e0b70060370066360065b601e53600e4b60063360062b600e2360061b600a1360060b6005f360063b500a2c500a34302234200e541005e3e03a4bd04a13d005e3c00a53a02a23a0066380124b7), 27, true)

set_option maxRecDepth 100000 in
def moved224 : List Ant :=
  (packedColony (fromWords 650 0xe4c70165c600e44300e3c200e1c000e1bf015d4100e73e00dfbe00ddbb0165bc015e3b01663a0164ba01673900e3370163b800e03600e0350165b600e2b400a44601a44701a0c7019fc60024c2019f42001e4001a5bf01a53d00203b001f3a01253b001f3900a1b700a1360021b601a03700e24501e0c700e4c401e1c60066c4006643005fc301e44200e2c0016044005ec000603e0166bf01ddbd01e3bc01dbbb01e33a0161bb00e4b60061b700623501dfb5015eb601e6ba00a3c5009dc20126bf01a53e012040011f3e001e3d01253c001fba01a43d009f3b00273a00273901a1380120b801a6b701243900e24601614a00e4c300e24301e2c400e0c200e04201e0c30163c3005e4200e03d00e2bd01dfbd0161be01663e01e0bc0161ba00e2b701613900e6c10022c4009ec2012743001f4201a13e01a4bf001f3b01a4bb00a0b90126b701a03900223500233400e5c901e2470065c401e14301624600e2be006843006143005fbe01dcbb00debc00e4b900e53600e5350164b800663501e4370163bb01e43501dfb6015f360161ca01264601a2c601a1ca009f4600254600a1c300273f01a0bd01253e00a43e011ebd00a4bc00273d01243d009dbd00273801a0bc01a6360121b701a1b5016247005dc000debe0065bb015ec100e53c00e3ba00e43801633c01e1b800e2b500e03701e2390065b8006035005fb80023c40123ca00234400a2c2019ec300a3be0020c4001ebc01a5c10121c500a3bd011fbf001ebf0025be00a43c0023ba0121c000a13b0020ba01203a00a5390025b7009f370124b60020b20064490161c90162c901e0c10163c60066c30061c5015f3f01e33d01dd3b00e13a00e4b3005f370060b801244400a34401a14c00a1c600a0480026440021c400243f01a2bf0021bf01224600a339001cbb00a03c01253d01a3bf001fbb01213801a4ba00a03501a3c601e4c90066c500df4301e64400614601e044005e3f01dfbf015ebe00e03b0165be00653800e1bb00663601e33c0160b90060b601e0b80061c60165370123c60120c700214200a33d012244019f4401a1c501a5400122420025bd01a44200a2ba011ebe01244001a1bc00213b00a4360022b90025b500a0b201e54300e34101e4bf005d3f005d4001614100e63c00623c0160be01e5b80161bc0063360125c601a2c9012641001fbc01263a0021ba01233c01273700a24600a14400634501624100e43f01604500dd3d00dcbe0066bb00e0bb01e0c000663b01de3b00e03800e4ba01df39005e36005f350023c3012245011f4400a0bb0125c3019ec101a5ba011d3b00a5360023bd019f3a0021c20160c50064c001de370063bc01e6b600df3800633a00a74400a0c2002340001dc2011fc50025bc01a03b0125ba01a6c000e04301ddbe0066b900673f01623d0165b901e0b901e43c01653900623800deb30025c501a6440020450025bb00a4be00a53800a4b501a2360061c701e24101e64201dc3c01e5bc01e43e0067c0015ebb0162be00663901e23b01e53800deb8015fba01e0390023c70124c7019e41002436009f3c019fbe009dbc00a3bc01e14101dfc101634000673b01603c0165bd01623701623f0164b9015fb900e13701a54700a74500a33a0123b70120bc0022c2016549005e4101e33e005f3900603900613a00e031015eb900a4440122c100204301a13a00264001a241002341015fc101e23c015f4300e23700e2bb01604301dec101613f00673c00dfb800e1ba01e4bb00e1b900e63d00e13f00a24701a1c1011cc40120c10020be0023bf01a23d01233e01244200a4c100db4300e2b60166be00e7ba00df3d005cc301e537005e3a001c3a01a2be01263d00243b0021bd00254000e2c201e64101e2c601e2c101614400e2350162440061c40161c300643800dcba0124c9009fbb01a44001a03a00a3c10125b40062c701de3f01654201634601dfbc00a24001244500a242019e4000a03d0026bc00a43b0024ba0026be00243e01e1c101e6be01e4410061470164b600613801e04101e4c00162bc015fc20160bf00603b00a0c600233d00223c01a03e0124410124c101233f006243016347005fbb01e6bc005f3801e0b401624201e4b401a14801a0450023bc0025380162c301e63b01e6b801df3c0024c501213e00253f0124bc01a33f001dc100df470060bd00e34701ddb901e3c00063bd00a23900a04100a1bb00a33e019d4000e03e01e63e01a4c500a0c101a04401a3b50122be01e6c200dbc001613e00e0ba0122c300213f0125bf0120bd01e03a0066bd00624001213a0124bf0022bc00a34001a0bf00663f005f3a00e3be015c3c006338005dbb01a43f01a0be009f3200a33c0123c20020380023b501e5be0064be01653c00223d011f3c01a44100a4c0011f4801e2bf00e2b90062bb0020c000a23b019cb901a5b6015fbd019ebf00223e01a0b300e1be00e13b015e4001e0bd00e3bb00663c0124c001203001a03f01243801a3b8011fb601a0b70062490121400063b90063410022ba00a43a0023be005f4100653f0123b60123c100223700ddc301dfb900e43d0062bf019d3b0167b701e33b019fc50020bf00a3bb01e1390060b7001dbb00a3c0011fb901a3410164bf00a6c30160c201e54001a2c301a0cb019f3d009c3b00e2420160c6002639005fc4002145009dbf0064c601de48005ec601e13c00a5c000a040019c40) (fromWords 0 0x0) (fromWords 0 0x0)).ants

end A326169Proof

-- Audited module AntMove224
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_224_0 : ((movedOn checkpoint223.1).drop 0).take 256 = ((moved224).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_224_1 : ((movedOn checkpoint223.1).drop 256).take 256 = ((moved224).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_Move_224_2 : (movedOn checkpoint223.1).drop 512 = (moved224).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

private theorem tail_Move_224_1 :
    (movedOn checkpoint223.1).drop 256 = (moved224).drop 256 := by
  apply take_drop_eq 256
  · exact part_Move_224_1
  · simpa only [List.drop_drop] using part_Move_224_2
private theorem tail_Move_224_0 :
    (movedOn checkpoint223.1).drop 0 = (moved224).drop 0 := by
  apply take_drop_eq 256
  · exact part_Move_224_0
  · simpa only [List.drop_drop] using tail_Move_224_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_Move_224 :
    movedOn checkpoint223.1 = moved224 := by
  simpa only [List.drop_zero] using tail_Move_224_0

end A326169Proof

-- Audited module Antants224
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_224_0 : (((stage moved224 checkpoint224.1.black checkpoint223.1.eggs).ants).drop 0).take 256 = ((checkpoint224.1.ants).drop 0).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_224_1 : (((stage moved224 checkpoint224.1.black checkpoint223.1.eggs).ants).drop 256).take 256 = ((checkpoint224.1.ants).drop 256).take 256 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_ants_224_2 : ((stage moved224 checkpoint224.1.black checkpoint223.1.eggs).ants).drop 512 = (checkpoint224.1.ants).drop 512 := by
  apply list_eq_of_bool_check
  decide +kernel

private theorem tail_ants_224_1 :
    ((stage moved224 checkpoint224.1.black checkpoint223.1.eggs).ants).drop 256 = (checkpoint224.1.ants).drop 256 := by
  apply take_drop_eq 256
  · exact part_ants_224_1
  · simpa only [List.drop_drop] using part_ants_224_2
private theorem tail_ants_224_0 :
    ((stage moved224 checkpoint224.1.black checkpoint223.1.eggs).ants).drop 0 = (checkpoint224.1.ants).drop 0 := by
  apply take_drop_eq 256
  · exact part_ants_224_0
  · simpa only [List.drop_drop] using tail_ants_224_1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_ants_224 :
    (stage moved224 checkpoint224.1.black checkpoint223.1.eggs).ants = checkpoint224.1.ants := by
  simpa only [List.drop_zero] using tail_ants_224_0

end A326169Proof

-- Audited module Antblack224
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_black_224_0 : (flipOccupied checkpoint223.1.black checkpoint223.1.ants).drop 0 = (checkpoint224.1.black).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_black_224 :
    flipOccupied checkpoint223.1.black checkpoint223.1.ants = checkpoint224.1.black := by
  simpa only [List.drop_zero] using part_black_224_0

end A326169Proof

-- Audited module Anteggs224
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem part_eggs_224_0 : ((stage moved224 checkpoint224.1.black checkpoint223.1.eggs).eggs).drop 0 = (checkpoint224.1.eggs).drop 0 := by
  apply list_eq_of_bool_check
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem check_eggs_224 :
    (stage moved224 checkpoint224.1.black checkpoint223.1.eggs).eggs = checkpoint224.1.eggs := by
  simpa only [List.drop_zero] using part_eggs_224_0

end A326169Proof

-- Audited module AntBlock224
namespace A326169Proof
open OMA.S_oeis_a326169

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem event223 : hasMating checkpoint223.1 = true := by
  have ha : checkpoint223.1.ants[3]? = some (⟨(-3, 2), 0, true⟩ : Ant) := by decide +kernel
  have hb : checkpoint223.1.ants[202]? = some (⟨(-3, 2), 1, false⟩ : Ant) := by decide +kernel
  exact mate_of_two _ _ _ (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) rfl rfl rfl

theorem audit_at224 : audit 224 = checkpoint224 := by
  have hstate : step checkpoint223.1 = checkpoint224.1 := by
    rw [step_eq_stage, check_Move_224, check_black_224]
    exact colony_eq_fields check_ants_224 rfl check_eggs_224
  have hcheck : auditBlock 223 1 checkpoint223 = checkpoint224 := by
    calc
      auditBlock 223 1 checkpoint223 = (step checkpoint223.1, 27, true) :=
        late_audit_of_mate 223 checkpoint223.1 (by decide) event223
      _ = checkpoint224 := congrArg (fun s => (s, 27, true)) hstate
  calc
    audit 224 = auditBlock 223 1 (audit 223) := (block_eq 223 1).symm
    _ = auditBlock 223 1 checkpoint223 := congrArg (auditBlock 223 1) audit_at223
    _ = checkpoint224 := hcheck

end A326169Proof

-- Audited module AntEarlier
namespace A326169Earlier

open OMA.S_oeis_a326169 A326169Proof

/-- Protected core at iteration 224, under the original transition. -/
private def region : List Cell := [(-3, 0), (-3, 1), (-2, 0), (-2, 1), (-2, 2), (-1, 0), (-1, 1), (-1, 2), (0, 0), (0, 1), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)]
private def startBlack : List Cell := [(-3, 0), (-1, 0), (-1, 2), (0, 1), (2, 5), (3, 4), (3, 6)]
private def phase (i : Fin 8) : List Ant :=
  match i.val with
  | 0 => [⟨(-2, 1), 0, false⟩, ⟨(-3, 0), 2, false⟩, ⟨(-2, 0), 2, true⟩, ⟨(-2, 2), 0, true⟩,
      ⟨(-3, 1), 0, true⟩, ⟨(-1, 2), 0, false⟩, ⟨(-1, 1), 2, true⟩, ⟨(-2, 1), 2, true⟩,
      ⟨(0, 1), 0, false⟩, ⟨(-1, 0), 2, true⟩, ⟨(-1, 1), 0, false⟩, ⟨(0, 0), 2, false⟩,
      ⟨(3, 6), 0, false⟩, ⟨(2, 6), 0, true⟩, ⟨(2, 5), 2, false⟩, ⟨(2, 5), 3, false⟩,
      ⟨(3, 4), 1, false⟩, ⟨(3, 5), 1, true⟩, ⟨(3, 5), 2, true⟩, ⟨(2, 4), 3, false⟩]
  | 1 => [⟨(-1, 1), 1, false⟩, ⟨(-2, 0), 1, false⟩, ⟨(-3, 0), 3, true⟩, ⟨(-1, 2), 1, true⟩,
      ⟨(-2, 1), 1, true⟩, ⟨(-2, 2), 3, false⟩, ⟨(-2, 1), 3, true⟩, ⟨(-3, 1), 3, true⟩,
      ⟨(-1, 1), 3, false⟩, ⟨(0, 0), 1, true⟩, ⟨(0, 1), 1, false⟩, ⟨(-1, 0), 3, false⟩,
      ⟨(2, 6), 3, false⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 5), 1, false⟩, ⟨(2, 4), 2, false⟩,
      ⟨(3, 5), 0, false⟩, ⟨(3, 4), 2, true⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 5), 0, false⟩]
  | 2 => [⟨(-1, 2), 0, false⟩, ⟨(-2, 1), 0, false⟩, ⟨(-3, 1), 0, true⟩, ⟨(-1, 1), 2, true⟩,
      ⟨(-2, 2), 0, true⟩, ⟨(-2, 1), 2, false⟩, ⟨(-2, 0), 2, true⟩, ⟨(-3, 0), 2, true⟩,
      ⟨(-1, 0), 2, false⟩, ⟨(0, 1), 0, true⟩, ⟨(0, 0), 2, false⟩, ⟨(-1, 1), 0, false⟩,
      ⟨(2, 5), 2, false⟩, ⟨(3, 5), 2, true⟩, ⟨(3, 6), 0, false⟩, ⟨(3, 4), 1, false⟩,
      ⟨(2, 5), 3, false⟩, ⟨(2, 4), 3, true⟩, ⟨(2, 6), 0, true⟩, ⟨(3, 5), 1, false⟩]
  | 3 => [⟨(-2, 2), 3, false⟩, ⟨(-1, 1), 1, false⟩, ⟨(-2, 1), 1, true⟩, ⟨(-2, 1), 3, true⟩,
      ⟨(-1, 2), 1, true⟩, ⟨(-3, 1), 3, false⟩, ⟨(-3, 0), 3, true⟩, ⟨(-2, 0), 1, true⟩,
      ⟨(0, 0), 1, false⟩, ⟨(-1, 1), 3, true⟩, ⟨(-1, 0), 3, false⟩, ⟨(0, 1), 1, false⟩,
      ⟨(3, 5), 1, false⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 6), 3, false⟩, ⟨(3, 5), 0, false⟩,
      ⟨(2, 4), 2, false⟩, ⟨(2, 5), 0, true⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 4), 2, false⟩]
  | 4 => [⟨(-2, 1), 2, false⟩, ⟨(-1, 2), 0, false⟩, ⟨(-2, 2), 0, true⟩, ⟨(-2, 0), 2, true⟩,
      ⟨(-1, 1), 2, true⟩, ⟨(-3, 0), 2, false⟩, ⟨(-3, 1), 0, true⟩, ⟨(-2, 1), 0, true⟩,
      ⟨(0, 1), 0, false⟩, ⟨(-1, 0), 2, true⟩, ⟨(-1, 1), 0, false⟩, ⟨(0, 0), 2, false⟩,
      ⟨(3, 6), 0, false⟩, ⟨(2, 6), 0, true⟩, ⟨(2, 5), 2, false⟩, ⟨(2, 5), 3, false⟩,
      ⟨(3, 4), 1, false⟩, ⟨(3, 5), 1, true⟩, ⟨(3, 5), 2, true⟩, ⟨(2, 4), 3, false⟩]
  | 5 => [⟨(-3, 1), 3, false⟩, ⟨(-2, 2), 3, false⟩, ⟨(-1, 2), 1, true⟩, ⟨(-3, 0), 3, true⟩,
      ⟨(-2, 1), 3, true⟩, ⟨(-2, 0), 1, false⟩, ⟨(-2, 1), 1, true⟩, ⟨(-1, 1), 1, true⟩,
      ⟨(-1, 1), 3, false⟩, ⟨(0, 0), 1, true⟩, ⟨(0, 1), 1, false⟩, ⟨(-1, 0), 3, false⟩,
      ⟨(2, 6), 3, false⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 5), 1, false⟩, ⟨(2, 4), 2, false⟩,
      ⟨(3, 5), 0, false⟩, ⟨(3, 4), 2, true⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 5), 0, false⟩]
  | 6 => [⟨(-3, 0), 2, false⟩, ⟨(-2, 1), 2, false⟩, ⟨(-1, 1), 2, true⟩, ⟨(-3, 1), 0, true⟩,
      ⟨(-2, 0), 2, true⟩, ⟨(-2, 1), 0, false⟩, ⟨(-2, 2), 0, true⟩, ⟨(-1, 2), 0, true⟩,
      ⟨(-1, 0), 2, false⟩, ⟨(0, 1), 0, true⟩, ⟨(0, 0), 2, false⟩, ⟨(-1, 1), 0, false⟩,
      ⟨(2, 5), 2, false⟩, ⟨(3, 5), 2, true⟩, ⟨(3, 6), 0, false⟩, ⟨(3, 4), 1, false⟩,
      ⟨(2, 5), 3, false⟩, ⟨(2, 4), 3, true⟩, ⟨(2, 6), 0, true⟩, ⟨(3, 5), 1, false⟩]
  | _ => [⟨(-2, 0), 1, false⟩, ⟨(-3, 1), 3, false⟩, ⟨(-2, 1), 3, true⟩, ⟨(-2, 1), 1, true⟩,
      ⟨(-3, 0), 3, true⟩, ⟨(-1, 1), 1, false⟩, ⟨(-1, 2), 1, true⟩, ⟨(-2, 2), 3, true⟩,
      ⟨(0, 0), 1, false⟩, ⟨(-1, 1), 3, true⟩, ⟨(-1, 0), 3, false⟩, ⟨(0, 1), 1, false⟩,
      ⟨(3, 5), 1, false⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 6), 3, false⟩, ⟨(3, 5), 0, false⟩,
      ⟨(2, 4), 2, false⟩, ⟨(2, 5), 0, true⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 4), 2, false⟩]

private def paint (i : Fin 8) : List Cell :=
  if i.val % 2 = 0 then startBlack else region.filter (fun p => !startBlack.contains p)

private theorem moves (i : Fin 8) :
    (phase i).map (advance (paint i)) = phase (i + 1) := by
  revert i
  decide +kernel

private theorem stays (i : Fin 8) :
    ((phase i).map Ant.cell).all region.contains = true := by
  revert i
  decide +kernel

private theorem covers (i : Fin 8) :
    region.all ((phase i).map Ant.cell).contains = true := by
  revert i
  decide +kernel

private theorem mating (i : Fin 8) :
    (phase i).any (fun a =>
      a.male && (phase i).any (fun b => !b.male && a.cell == b.cell)) = true := by
  revert i
  decide +kernel

private theorem paint_flip (i : Fin 8) :
    region.all (fun p => (paint (i + 1)).contains p == !(paint i).contains p) = true := by
  revert i
  decide +kernel

private theorem filter_contains {xs : List Cell} {f : Cell → Bool} {p : Cell} :
    (xs.filter f).contains p = (xs.contains p && f p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filter, Bool.and_eq_true]

private theorem occupied_flip (s : Colony) (p : Cell) (h : p ∈ s.ants.map Ant.cell) :
    (flipOccupied s.black s.ants).contains p = !s.black.contains p := by
  have hp := List.contains_iff_mem.mpr h
  unfold flipOccupied
  simp only [List.contains_append, filter_contains, Std.TreeSet.contains_toList,
    Std.TreeSet.contains_ofList, hp, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_or]

private def tracksCore (s : Colony) (i : Fin 8) : Prop :=
  (∀ a ∈ phase i, a ∈ s.ants) ∧ ∀ p ∈ region, s.black.contains p = (paint i).contains p

set_option maxHeartbeats 1200000 in
private theorem protected_step (s : Colony) (i : Fin 8) (h : tracksCore s i) :
    tracksCore (step s) (i + 1) := by
  obtain ⟨ha, hc⟩ := h
  constructor
  · intro a am
    rw [← moves i, List.mem_map] at am
    obtain ⟨b, bm, rfl⟩ := am
    have hb : b.cell ∈ region :=
      List.contains_iff_mem.mp ((List.all_eq_true.mp (stays i)) _ (List.mem_map.mpr ⟨b, bm, rfl⟩))
    have he : advance (paint i) b =
        advanceFrom (Std.TreeSet.ofList s.black).contains b := by
      have hh : (Std.TreeSet.ofList s.black).contains b.cell = (paint i).contains b.cell := by
        rw [Std.TreeSet.contains_ofList, hc b.cell hb]
      simp only [advance, advanceFrom, hh]
    rw [he]
    simp only [step]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨b, ha b bm, rfl⟩)
  · intro p pm
    have hmem : p ∈ (phase i).map Ant.cell :=
      List.contains_iff_mem.mp ((List.all_eq_true.mp (covers i)) _ pm)
    obtain ⟨a, am, ap⟩ := List.mem_map.mp hmem
    have hoccupied : p ∈ s.ants.map Ant.cell := List.mem_map.mpr ⟨a, ha a am, ap⟩
    have he := (List.all_eq_true.mp (paint_flip i)) p pm
    change (flipOccupied s.black s.ants).contains p = (paint (i + 1)).contains p
    rw [occupied_flip s p hoccupied, hc p pm]
    exact (beq_iff_eq.mp he).symm

private theorem protected_mates (s : Colony) (i : Fin 8) (h : tracksCore s i) :
    hasMating s = true := by
  obtain ⟨a, am, ha⟩ := List.any_eq_true.mp (mating i)
  simp only [Bool.and_eq_true] at ha
  obtain ⟨hm, he⟩ := ha
  obtain ⟨b, bm, hb⟩ := List.any_eq_true.mp he
  apply List.any_eq_true.mpr
  refine ⟨a, h.1 a am, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨hm, List.any_eq_true.mpr ⟨b, h.1 b bm, hb⟩⟩

private def coreCheck (s : Colony) : Bool :=
  (phase 0).all (fun a => s.ants.any (fun b => decide (a = b))) &&
    region.all (fun p => s.black.contains p == (paint 0).contains p)

private theorem coreCheck_sound (s : Colony) (h : coreCheck s = true) : tracksCore s 0 := by
  simp only [coreCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  refine ⟨?_, h.2⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := h.1 a ha
  exact hb

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem prefix_certificate :
    (let v := audit 224; v.2.1 = 27 ∧ v.2.2 = true ∧ coreCheck v.1 = true) := by
  change (audit 224).2.1 = 27 ∧ (audit 224).2.2 = true ∧ coreCheck (audit 224).1 = true
  rw [audit_at224]
  decide +kernel

private theorem after_core (d : Nat) : ∃ i : Fin 8, tracksCore (colony (224 + d)) i := by
  induction d with
  | zero =>
    refine ⟨0, coreCheck_sound _ ?_⟩
    rw [← audit_state]
    exact prefix_certificate.2.2
  | succ d ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, protected_step _ _ hi⟩

theorem all_mating_after_156 (t : Nat) (ht : 156 ≤ t) : matesAt t := by
  by_cases h : t < 224
  · exact audit_mating 224 prefix_certificate.2.1 t ht h
  · have he : t = 224 + (t - 224) := by omega
    rw [he]
    obtain ⟨i, hi⟩ := after_core (t - 224)
    exact protected_mates _ i hi

private theorem count_tail (d : Nat) : Nat.count matesAt (156 + d) = 27 + d := by
  induction d with
  | zero =>
    have h := (congrArg (Nat.count matesAt) (by decide : min 224 156 = 156)).symm
    simpa only [Nat.add_zero] using h.trans ((audit_count 224).symm.trans prefix_certificate.1)
  | succ d ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, if_pos (all_mating_after_156 _ (by omega))]
    omega

theorem exact_target : type_of% @OMA.S_oeis_a326169.main := by
  intro n hn
  have ht : 156 ≤ n + 128 := by omega
  have h := Nat.nth_count (all_mating_after_156 (n + 128) ht)
  have he : Nat.count matesAt (n + 128) = n - 1 := by
    rw [show n + 128 = 156 + (n - 28) by omega, count_tail]
    omega
  rwa [he] at h

end A326169Earlier

end

theorem OMA.solution : type_of% @OMA.S_oeis_a326169.main := A326169Earlier.exact_target
