import Basis.Verwijzing
import Basis.Kalender

/-!
# Mediawet 2008, afdeling 2.2.2: wie mag meedoen aan de landelijke publieke omroep

Bron: BWBR0025028, toestand 2026-10-31. Art. 2.23 lid 2, 2.24, 2.26, 2.29 lid 1, 2.32 lid 1, 2.142a lid 1 en 2, 2.178 lid 1 en 2,
9.14d en 9.14d1. <https://wetten.overheid.nl/BWBR0025028/2026-10-31>

Uitgewerkt is de voorlopige erkenning, voor een nieuwe omroepvereniging. De gewone erkenning (art. 2.25) ontbreekt nog.
Bedragen zijn in eurocent.
-/

namespace Wetgeving.Mediawet2008

open Wetgeving.Kalender (jarenLater)

/-! ## De omroepvereniging en haar organisatie -/

/-- Art. 2.24 lid 1 onder e: de contributie is ten minste € 8,50 per jaar. Lid 2 laat een ander bedrag toe bij algemene maatregel van
bestuur; daar is niet naar gezocht. -/
@[artikel "2.24" 1]
def art2_24_minimumcontributie : Nat := 850

/-- Art. 2.24 lid 1: de kenmerken van een omroepvereniging. -/
@[artikel "2.24" 1]
structure Omroepvereniging where
  /-- a: rechtspersoon naar Nederlands recht met volledige rechtsbevoegdheid. -/
  volledigRechtsbevoegd : Bool
  /-- b: statutair doel is uitsluitend of hoofdzakelijk landelijk publiek media-aanbod. -/
  doelMediaAanbod : Bool
  /-- c: zij vertegenwoordigt een in de statuten aangeduide stroming. -/
  stroming : Bool
  /-- d: leden hebben op democratisch aanvaardbare wijze invloed op het beleid (oordeel). -/
  ledeninvloed : Bool
  /-- e: jaarlijkse contributie. -/
  contributie : Nat
  deriving DecidableEq, Repr

@[artikel "2.24" 1]
def Omroepvereniging.voldoet (v : Omroepvereniging) : Bool :=
  v.volledigRechtsbevoegd && v.doelMediaAanbod && v.stroming && v.ledeninvloed && decide (art2_24_minimumcontributie ≤ v.contributie)

/-- De organisatie van een landelijke publieke media-instelling (art. 2.142a en 2.178). Alle velden zijn oordelen. -/
@[artikel "2.142a", artikel "2.178"]
structure Organisatie where
  /-- Art. 2.142a lid 1 onder a: de bestuurlijke inrichting is sober, doelmatig en evenwichtig. -/
  soberDoelmatigEvenwichtig : Bool := true
  /-- Onder b: helder onderscheid tussen dagelijks bestuur en toezichthoudend orgaan. -/
  bestuurEnToezichtGescheiden : Bool := true
  /-- Onder c: deugdelijk, onafhankelijk en deskundig toezicht. -/
  deugdelijkToezicht : Bool := true
  /-- Onder d: toezichthouders worden benoemd op basis van vooraf vastgestelde openbare profielen. -/
  openbareProfielen : Bool := true
  /-- Lid 2: volgt zo veel als mogelijk de aanbevelingen van de gedragscode (art. 2.3 lid 2). -/
  volgtGedragscode : Bool := true
  /-- Art. 2.178 lid 1: een deugdelijke inrichting, sturing en beheersing van de bedrijfsprocessen is gewaarborgd. -/
  procesbeheersing : Bool := true
  /-- Art. 2.178 lid 2: een deugdelijke administratie waaruit de toezichthouder te allen tijde de nodige informatie krijgt. -/
  administratie : Bool := true
  deriving DecidableEq, Repr

@[artikel "2.142a" 1, artikel "2.142a" 2]
def Organisatie.bestuurInOrde (o : Organisatie) : Bool :=
  o.soberDoelmatigEvenwichtig && o.bestuurEnToezichtGescheiden && o.deugdelijkToezicht && o.openbareProfielen && o.volgtGedragscode

@[artikel "2.178" 1, artikel "2.178" 2]
def Organisatie.bedrijfsvoeringInOrde (o : Organisatie) : Bool := o.procesbeheersing && o.administratie

/-- Art. 2.26 lid 1 onder g: voldoet aan art. 2.142a lid 1 en 2 en art. 2.178 lid 1 en 2. -/
@[artikel "2.26" 1]
def Organisatie.voldoet (o : Organisatie) : Bool := o.bestuurInOrde && o.bedrijfsvoeringInOrde

/-! ## Toelating -/

/-- Een omroepvereniging die een voorlopige erkenning wil of heeft (art. 2.26 lid 1). -/
@[artikel "2.26" 1]
structure Aspirant where
  vereniging : Omroepvereniging
  /-- a: had in de vorige periode al een (voorlopige) erkenning, of was toen vertegenwoordigd in een erkende samenwerkingsomroep. -/
  eerderErkend : Bool := false
  /-- b -/
  leden : Nat
  /-- c: het saldo van de reserve op 31 december vóór de ingang van de erkenning. -/
  saldoReserve : Int
  /-- d: onderscheidt zich zo dat de verscheidenheid groeit en vernieuwt (oordeel). -/
  onderscheidend : Bool
  /-- e: de voorschriften over ledenwerving zijn nageleefd (art. 2.137). -/
  ledenwervingInOrde : Bool
  /-- f: draagt de verzorging op aan de NTR of een erkende omroeporganisatie, met wie zij het eens is. -/
  verzorgingOpgedragen : Bool
  /-- g -/
  organisatie : Organisatie
  deriving DecidableEq, Repr

/-- Art. 2.26 lid 1 onder b. -/
@[artikel "2.26" 1]
def art2_26_minimumleden : Nat := 50000

/-- Art. 2.23 lid 2, 2.24 en 2.26 lid 1: alleen een vereniging die aan alles voldoet, komt voor een voorlopige erkenning in aanmerking. -/
@[artikel "2.23" 2, artikel "2.26" 1]
def Aspirant.inAanmerking (a : Aspirant) : Bool :=
  a.vereniging.voldoet && !a.eerderErkend && decide (art2_26_minimumleden ≤ a.leden) && decide (0 ≤ a.saldoReserve) &&
    a.onderscheidend && a.ledenwervingInOrde && a.verzorgingOpgedragen && a.organisatie.voldoet

/-- Art. 2.32 lid 1: de minister moet de aanvraag afwijzen als niet is voldaan aan art. 2.24 of 2.26 lid 1 onder a, b en d tot en met g.
Onderdeel c, het saldo van de reserve, staat er niet bij. -/
@[artikel "2.32" 1]
def Aspirant.moetAfwijzen (a : Aspirant) : Bool :=
  !a.vereniging.voldoet || a.eerderErkend || decide (a.leden < art2_26_minimumleden) || !a.onderscheidend || !a.ledenwervingInOrde ||
    !a.verzorgingOpgedragen || !a.organisatie.voldoet

/-- Wie niet hoeft te worden afgewezen, komt in aanmerking zodra ook het saldo niet negatief is. Het saldo is de enige eis die de
verplichte afwijzing overslaat. -/
theorem inAanmerking_iff (a : Aspirant) : a.inAanmerking = (!a.moetAfwijzen && decide (0 ≤ a.saldoReserve)) := by
  have h : decide (a.leden < art2_26_minimumleden) = !decide (art2_26_minimumleden ≤ a.leden) := by
    simp [← Nat.not_le]
  simp only [Aspirant.inAanmerking, Aspirant.moetAfwijzen, h]
  cases a.vereniging.voldoet <;> cases a.eerderErkend <;> cases a.onderscheidend <;> cases a.ledenwervingInOrde <;>
    cases a.verzorgingOpgedragen <;> cases a.organisatie.voldoet <;> cases decide (art2_26_minimumleden ≤ a.leden) <;>
    cases decide (0 ≤ a.saldoReserve) <;> rfl

/-- De grenzen van de toelating: 50.000 leden en € 8,50 zijn genoeg, één lid of één cent minder niet. Van de organisatie moeten zowel de beheersing als
de administratie in orde zijn (art. 2.178 lid 1 en 2). -/
theorem toelating_grenzen (a : Aspirant) (h : a.inAanmerking = true) :
    ({ a with leden := 50000 } : Aspirant).inAanmerking = true ∧ ({ a with leden := 49999 } : Aspirant).inAanmerking = false ∧
    ({ a with vereniging := { a.vereniging with contributie := 850 } } : Aspirant).inAanmerking = true ∧
    ({ a with vereniging := { a.vereniging with contributie := 849 } } : Aspirant).inAanmerking = false ∧
    ({ a with organisatie := { a.organisatie with procesbeheersing := false } } : Aspirant).inAanmerking = false ∧
    ({ a with organisatie := { a.organisatie with administratie := false } } : Aspirant).inAanmerking = false := by
  simp only [Aspirant.inAanmerking, Omroepvereniging.voldoet, Bool.and_eq_true] at h
  simp [Aspirant.inAanmerking, Omroepvereniging.voldoet, Organisatie.voldoet, Organisatie.bedrijfsvoeringInOrde, art2_26_minimumleden,
    art2_24_minimumcontributie] at h ⊢
  simp_all

/-! ## Hoe lang een erkenning geldt -/

/-- Art. 2.29 lid 1: vijf jaar, gelijk met een periode van de concessie. Geeft de laatste dag. -/
@[artikel "2.29" 1]
def art2_29_laatsteDag (begin_ : Dag) : Dag := jarenLater begin_ 5 - 1

/-- Een wet die lopende erkenningen van rechtswege verlengt. -/
@[artikel "9.14d", artikel "9.14d1"]
structure Verlenging where
  inwerking : Dag
  jaren : Nat
  deriving DecidableEq, Repr

/-- Art. 9.14d: één jaar erbij voor wat gold op 1 februari 2020 (Stb. 2020, 27). -/
@[artikel "9.14d"]
def art9_14d : Verlenging := ⟨Datum.nr ⟨2020, 2, 1⟩, 1⟩

/-- Art. 9.14d1: twee jaar erbij voor wat gold op 11 september 2025 (Stb. 2025, 185). -/
@[artikel "9.14d1"]
def art9_14d1 : Verlenging := ⟨Datum.nr ⟨2025, 9, 11⟩, 2⟩

/-- Alleen een erkenning die op de dag van inwerkingtreding geldt, wordt verlengd. -/
@[artikel "9.14d", artikel "9.14d1"]
def Verlenging.pasToe (v : Verlenging) (begin_ laatste : Dag) : Dag :=
  if begin_ ≤ v.inwerking && v.inwerking ≤ laatste then jarenLater (laatste + 1) v.jaren - 1 else laatste

/-- De laatste dag van een erkenning, met de verlengingen. Daarna vervalt zij van rechtswege (art. 2.29 lid 1). -/
@[artikel "2.29" 1, artikel "9.14d", artikel "9.14d1"]
def laatsteDagErkenning (begin_ : Dag) : Dag :=
  art9_14d1.pasToe begin_ (art9_14d.pasToe begin_ (art2_29_laatsteDag begin_))

/-- De erkenning loopt op deze dag, als zij niet is ingetrokken. -/
@[artikel "2.29" 1]
def erkenningLoopt (begin_ d : Dag) : Bool := decide (begin_ ≤ d) && decide (d ≤ laatsteDagErkenning begin_)

/-- De periode die in 2022 begon, eindigde volgens art. 2.29 op 31 december 2026 en loopt nu tot en met 31 december 2028. De periode van
2016 kreeg één jaar extra; daardoor sluiten de twee op elkaar aan. -/
theorem periode2022 :
    art2_29_laatsteDag (Datum.nr ⟨2022, 1, 1⟩) = Datum.nr ⟨2026, 12, 31⟩ ∧
    laatsteDagErkenning (Datum.nr ⟨2022, 1, 1⟩) = Datum.nr ⟨2028, 12, 31⟩ ∧
    laatsteDagErkenning (Datum.nr ⟨2016, 1, 1⟩) + 1 = Datum.nr ⟨2022, 1, 1⟩ := by decide +kernel

end Wetgeving.Mediawet2008
