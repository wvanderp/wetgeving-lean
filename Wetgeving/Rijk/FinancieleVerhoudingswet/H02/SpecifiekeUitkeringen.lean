import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidies

/-!
# Financiële-verhoudingswet: specifieke uitkeringen (art. 15a lid 1 en 2 en art. 17 lid 1–5)

Bron: BWBR0008290, toestand 2024-01-01.
-/

namespace Wetgeving.FinancieleVerhoudingswet

/-- Een bijdrage aan een gemeente of provincie. -/
structure Bijdrage where
  uitRijksKas : Bool := true
  onderVoorwaarden : Bool := true
  /-- Ten behoeve van een bepaald openbaar belang. -/
  bepaaldOpenbaarBelang : Bool := true
  /-- Lid 2: de gemeente is marktpartij, werkgever, eigenaar of huurder en krijgt haar onder dezelfde voorwaarden als ieder ander. -/
  zoalsIederAnder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 15a lid 1 en 2: dit is een specifieke uitkering. -/
@[artikel "15a" 1, artikel "15a" 2]
def art15a_specifiekeUitkering (b : Bijdrage) : Bool :=
  b.uitRijksKas && b.onderVoorwaarden && b.bepaaldOpenbaarBelang && !b.zoalsIederAnder

/-- Waarin een specifieke uitkering is geregeld. -/
inductive Regelwijze where
  | wet
  /-- Een lagere regeling waarvoor een andere wet de grondslag geeft. -/
  | krachtensWet
  /-- Een algemene maatregel van bestuur op grond van lid 3. -/
  | amvb
  /-- Een ministeriële regeling zonder grondslag in een andere wet (lid 2 en 5). -/
  | ministerieleRegeling
  /-- Alleen een besluit, zonder regeling. -/
  | geenRegeling
  deriving DecidableEq, Repr

/-- De aard van de uitkering. -/
structure Aard where
  tijdelijk : Bool := false
  eenmalig : Bool := false
  /-- Lid 2: het geval van art. 4:23 Awb waarop de verstrekking steunt. -/
  geval : Awb.Art4_23_Grondslag := .geen
  deriving DecidableEq, Repr

/-- Lid 2: een geval van art. 4:23 lid 3 onder a Awb, in afwachting van een wettelijk voorschrift. -/
@[artikel "17" 2]
def Aard.inAfwachting (a : Aard) (nu : Dag) : Bool :=
  match a.geval with
  | .inAfwachting .. => Awb.art4_23_magVerstrekken nu a.geval
  | _ => false

/-- Lid 2: een geval van art. 4:23 lid 3 onder b, c of d Awb: een EU-programma, de begroting of een incidenteel geval. -/
@[artikel "17" 2]
def Aard.zonderVoorschrift (a : Aard) (nu : Dag) : Bool :=
  match a.geval with
  | .euProgramma | .begroting .. | .incidenteel _ => Awb.art4_23_magVerstrekken nu a.geval
  | _ => false

/-- Art. 17 lid 1, 2, 3 en 5: mag deze uitkering op dag `nu` zo worden geregeld? In de gevallen b tot en met d van art. 4:23 lid 3 Awb geldt lid 1 niet;
dan is geen regeling nodig. -/
@[artikel "17" 1, artikel "17" 2, artikel "17" 3, artikel "17" 5]
def art17_magZo (a : Aard) (nu : Dag) : Regelwijze → Bool
  | .wet | .krachtensWet => true
  | .amvb => a.tijdelijk || a.zonderVoorschrift nu
  | .ministerieleRegeling => a.eenmalig || a.inAfwachting nu || a.zonderVoorschrift nu
  | .geenRegeling => a.zonderVoorschrift nu

/-- Art. 17 lid 4: de maatregel van lid 3 vervalt vier jaren nadat hij in werking is getreden, tenzij vóór dat tijdstip een wetsvoorstel is ingediend dat de
uitkering regelt. `ingediend`: de dag daarvan. -/
@[artikel "17" 4]
def art17_lid4_verval (inWerking : Dag) (ingediend : Option Dag) : Option Dag :=
  let einde := Kalender.jarenLater inWerking 4
  if ingediend.any (fun d => decide (d < einde)) then none else some einde

/-- **Een uitkering die elk jaar terugkomt, vraagt een grondslag in een wet**: een maatregel van bestuur of een losse ministeriële regeling is dan niet
genoeg. -/
theorem art17_terugkerend (r : Regelwijze) (nu : Dag) : art17_magZo {} nu r = true ↔ r = .wet ∨ r = .krachtensWet := by
  cases r <;> simp [art17_magZo, Aard.inAfwachting, Aard.zonderVoorschrift]

/-- Een tijdelijke uitkering mag bij maatregel van bestuur, een eenmalige bij ministeriële regeling; andersom mag het niet. -/
theorem art17_tijdelijkEnEenmalig (nu : Dag) :
    art17_magZo { tijdelijk := true } nu .amvb = true ∧ art17_magZo { tijdelijk := true } nu .ministerieleRegeling = false ∧
    art17_magZo { eenmalig := true } nu .ministerieleRegeling = true ∧ art17_magZo { eenmalig := true } nu .amvb = false ∧
    art17_magZo { tijdelijk := true, eenmalig := true } nu .geenRegeling = false := by
  simp [art17_magZo, Aard.inAfwachting, Aard.zonderVoorschrift]

/-- **Vooruitlopend op een wet moet er een ministeriële regeling zijn; voor een incidenteel geval is een besluit genoeg.** Het eerste kan een jaar, het tweede
ten hoogste vier. -/
theorem art17_lid2_awb :
    let vooruit : Aard := { geval := .inAfwachting (Datum.nr ⟨2026, 1, 1⟩) none }
    art17_magZo vooruit (Datum.nr ⟨2027, 1, 1⟩) .ministerieleRegeling = true ∧ art17_magZo vooruit (Datum.nr ⟨2027, 1, 2⟩) .ministerieleRegeling = false ∧
    art17_magZo vooruit (Datum.nr ⟨2026, 6, 1⟩) .geenRegeling = false ∧ art17_magZo { geval := .incidenteel 4 } 0 .geenRegeling = true ∧
    art17_magZo { geval := .incidenteel 5 } 0 .geenRegeling = false ∧ art17_magZo { geval := .euProgramma } 0 .geenRegeling = true := by decide +kernel

/-- **Een wetsvoorstel redt de maatregel alleen als het op tijd is ingediend**: op de dag van het verval is het te laat. -/
theorem art17_lid4_grenzen :
    let i := Datum.nr ⟨2027, 1, 1⟩
    art17_lid4_verval i none = some (Datum.nr ⟨2031, 1, 1⟩) ∧ art17_lid4_verval i (some (Datum.nr ⟨2030, 12, 31⟩)) = none ∧
    art17_lid4_verval i (some (Datum.nr ⟨2031, 1, 1⟩)) = some (Datum.nr ⟨2031, 1, 1⟩) := by decide +kernel

/-- **Zonder een van de drie kenmerken, of als gewone marktpartij, krijgt de gemeente geen specifieke uitkering.** -/
theorem art15a_grenzen (b : Bijdrage) : art15a_specifiekeUitkering b = true ↔
    b.uitRijksKas = true ∧ b.onderVoorwaarden = true ∧ b.bepaaldOpenbaarBelang = true ∧ b.zoalsIederAnder = false := by
  simp [art15a_specifiekeUitkering, and_assoc]

end Wetgeving.FinancieleVerhoudingswet
