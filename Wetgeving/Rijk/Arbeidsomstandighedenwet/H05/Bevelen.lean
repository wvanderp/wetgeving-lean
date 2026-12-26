import Basis.Kalender
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Notatie
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bijstand
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H04.NadereRegels

/-!
# Arbeidsomstandighedenwet, art. 27–29: eis, stillegging, bestuursdwang en werkonderbreking

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

De reeksen artikelen staan er zoals de wet ze geeft, in de notatie van de Wet op de economische delicten. `Samenhang/Handhaving.lean` rekent ermee.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open Wetgeving.Kalender (jarenLater maandenLater)
open WetEconomischeDelicten (Nummer Bepaling)

/-! ## De eis tot naleving (art. 27) -/

/-- Art. 27 lid 5: van welke bepalingen een eis naleving kan vragen. Art. 16 alleen voor zover de regels krachtens dat artikel dat bepalen. -/
@[artikel "27" 5]
def art27_lid5 : List Bepaling :=
  bepalingen!"3; 4; 5; 6; 8; 11; 12 lid 1,2; 13 lid 1 (eerste volzin); 13 lid 2,3,4,9,10; 13 lid 7 onder b; 14 lid 1,4,5; 14 lid 2 onder a,b,c,d,e,f; \
    14a lid 2,3,4; 15 lid 1,3; 16 (voor zover krachtens dat artikel bepaald); 18; 19"

/-- Art. 27 lid 6: van welke bepalingen een eis naleving kan vragen van de bedrijfsarts (g, h en j) of de andere deskundigen (i). -/
@[artikel "27" 6]
def art27_lid6 : List Bepaling := bepalingen!"14 lid 2 onder g,h,i,j"

/-- Art. 27 lid 5 en 6: kan er een eis worden gesteld over deze bepaling? -/
@[artikel "27" 5, artikel "27" 6]
def eisMogelijk (artikel : Nummer) (lid : Option Nat := none) (onder : Option Char := none) : Bool := (art27_lid5 ++ art27_lid6).any (·.omvat artikel lid onder)

/-- **Voor elke eis van art. 14 lid 2 is er iemand die kan worden aangesproken**: de werkgever via lid 5, de bedrijfsarts en de andere deskundigen via lid 6. De verdeling is dezelfde als bij de
overtredingen. -/
theorem eis_verdeling (e : Bijstandseis) : art27_lid5.any (·.omvat nr!"14" (some 2) (some e.letter)) = (e.verantwoordelijke == .werkgever) ∧
    art27_lid6.any (·.omvat nr!"14" (some 2) (some e.letter)) = (e.verantwoordelijke != .werkgever) := by cases e <;> decide +kernel

/-- Een eis (art. 27 lid 1–3). -/
@[artikel "27" 1, artikel "27" 2, artikel "27" 3]
structure Eis where
  /-- Lid 1: gesteld door een daartoe aangewezen toezichthouder. -/
  bevoegd : Bool
  /-- Lid 2: hij zegt welke regels hij uitwerkt. -/
  regelsVermeld : Bool
  /-- Lid 2: de laatste dag om te voldoen. -/
  termijn : Option Dag
  /-- Lid 3: de eis bepaalt dat hij ook voor de werknemers geldt. -/
  ookWerknemers : Bool := false
  deriving DecidableEq, Repr

/-- Art. 27 lid 1 en 2: de eis is geldig. -/
@[artikel "27" 1, artikel "27" 2]
def Eis.geldig (e : Eis) : Bool := e.bevoegd && e.regelsVermeld && e.termijn.isSome

/-- Art. 27 lid 3 en 4: moet deze persoon op dag `d` hebben voldaan? `v`: het voorschrift, voor wie volgens lid 4 met de werkgever gelijkstaat. -/
@[artikel "27" 3, artikel "27" 4]
def Eis.bindt (e : Eis) (v : Voorschrift) (n : Normadressaat) (d : Dag) : Bool :=
  e.geldig && e.termijn.any (· < d) && (if n = .werknemer then e.ookWerknemers else n.alsWerkgever v)

/-- **Een werknemer hoeft alleen iets als de eis dat zegt**; de werkgever altijd, zodra de termijn voorbij is. -/
theorem eis_werknemer (e : Eis) (h : e.geldig = true) (d t : Nat) (ht : e.termijn = some t) (hd : t < d) (v : Voorschrift) :
    e.bindt v .werknemer d = e.ookWerknemers ∧ e.bindt v .werkgever d = true := by
  simp [Eis.bindt, h, ht, hd, Normadressaat.alsWerkgever, Voorschrift.bindt]

/-- Een eis zonder termijn is geen eis. -/
theorem eis_zonderTermijn (b r w : Bool) : (Eis.mk b r none w).geldig = false := by simp [Eis.geldig]

/-! ## Stillegging bij gevaar (art. 28) -/

/-- Waarom het werk wordt stilgelegd (art. 28 lid 1 en 7). -/
@[artikel "28" 1, artikel "28" 7]
inductive Stillegreden where
  /-- Lid 1: ernstig gevaar voor personen, naar het redelijk oordeel van de toezichthouder. -/
  | ernstigGevaar
  /-- Lid 7: een epidemie van een A1-ziekte, of een directe dreiging daarvan; `ernstigNagelaten`: noodzakelijke maatregelen tegen besmetting ontbreken in ernstige mate. -/
  | epidemieA1 (ernstigNagelaten : Bool)
  | geen
  deriving DecidableEq, Repr

vereist WetPubliekeGezondheid art "1" voor Stillegreden omdat "art. 28 lid 7: infectieziekten van groep A1"

/-- Een bevel tot stillegging (art. 28). -/
@[artikel "28" 1, artikel "28" 2, artikel "28" 3, artikel "28" 4]
structure Stillegging where
  bevoegd : Bool
  reden : Stillegreden
  /-- Lid 3: er loopt nog een termijn van een eis. Dat staat een bevel niet in de weg. -/
  eisLooptNog : Bool := false
  /-- Lid 2: mondeling gegeven. -/
  mondeling : Bool := false
  /-- Lid 2: zo spoedig mogelijk schriftelijk bevestigd. -/
  bevestigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 28 lid 1, 3, 4 en 7: het bevel mag er zijn. Verdwijnt het gevaar, dan trekt de toezichthouder het in (lid 4). -/
@[artikel "28" 1, artikel "28" 3, artikel "28" 4, artikel "28" 7]
def Stillegging.terecht (s : Stillegging) : Bool :=
  s.bevoegd && match s.reden with | .ernstigGevaar => true | .epidemieA1 nagelaten => nagelaten | .geen => false

/-- Art. 28 lid 2: de vorm is in orde. -/
@[artikel "28" 2]
def Stillegging.vormInOrde (s : Stillegging) : Bool := !s.mondeling || s.bevestigd

/-- **De inspecteur hoeft niet te wachten tot de termijn van zijn eigen eis voorbij is**, en een bevel kan ter plekke, zolang er een brief volgt. -/
theorem stillegging_meteen : (Stillegging.mk true .ernstigGevaar true true false).terecht = true ∧ (Stillegging.mk true .ernstigGevaar true true false).vormInOrde = false ∧
    (Stillegging.mk true .geen false false false).terecht = false := by decide

/-! ## Stillegging bij herhaling (art. 28a) -/

/-- Art. 28a lid 1: "voor ten hoogste drie maanden". -/
@[artikel "28a" 1]
def art28a_maanden : Nat := 3

/-- Een waarschuwing na een overtreding, en wat daarna gebeurde (art. 28a). -/
@[artikel "28a" 1, artikel "28a" 2, artikel "28a" 3, artikel "28a" 4]
structure Recidivezaak where
  /-- Lid 1: schriftelijk gewaarschuwd na een beboetbare of strafbare overtreding; de dagtekening. -/
  waarschuwing : Option Dag
  /-- Lid 2: herhaling, of een latere overtreding van dezelfde of een soortgelijke verplichting; de dag van constatering. -/
  latereOvertreding : Option Dag
  /-- Lid 2: voor de eerste overtreding is een boete opgelegd of een proces-verbaal opgemaakt. -/
  eersteAfgedaan : Bool
  /-- Lid 3: vastgelegd in een boeterapport of proces-verbaal. -/
  vastgelegd : Bool
  deriving DecidableEq, Repr

/-- Art. 28a lid 4: de waarschuwing is op dag `d` nog niet vervallen. Zij vervalt als vijf jaren "zijn verstreken". -/
@[artikel "28a" 4]
def waarschuwingGeldt (dagtekening d : Dag) : Bool := decide (dagtekening ≤ d) && decide (d ≤ jarenLater dagtekening 5)

/-- Art. 28a lid 1–4: het bevel mag worden opgelegd, van dag `van` tot dag `tot`. Leeskeuze: de waarschuwing moet nog gelden op de dag waarop de latere overtreding is geconstateerd. -/
@[artikel "28a" 1, artikel "28a" 2, artikel "28a" 3, artikel "28a" 4]
def Recidivezaak.bevelMogelijk (z : Recidivezaak) (van tot : Dag) : Bool :=
  z.eersteAfgedaan && z.vastgelegd && z.latereOvertreding.any (fun o => z.waarschuwing.any (waarschuwingGeldt · o)) && decide (tot ≤ maandenLater van art28a_maanden)

/-- **Zonder waarschuwing vooraf gaat het bedrijf niet dicht**, hoe vaak het ook in de fout ging. Met een waarschuwing die ouder is dan vijf jaar ook niet. -/
theorem recidive_waarschuwing (l : Option Dag) (e v : Bool) (a b : Dag) : (Recidivezaak.mk none l e v).bevelMogelijk a b = false := by
  cases l <;> simp [Recidivezaak.bevelMogelijk]

/-- Een waarschuwing van 1 oktober 2021 telt nog op 1 oktober 2026, niet meer op 2 oktober. Een sluiting van 1 november tot 1 februari kan, tot 2 februari niet. -/
theorem recidive_termijnen : let z (o : Datum) : Recidivezaak := ⟨some (Datum.nr ⟨2021, 10, 1⟩), some o.nr, true, true⟩
    (z ⟨2026, 10, 1⟩).bevelMogelijk (Datum.nr ⟨2026, 11, 1⟩) (Datum.nr ⟨2027, 2, 1⟩) = true ∧
    (z ⟨2026, 10, 2⟩).bevelMogelijk (Datum.nr ⟨2026, 11, 1⟩) (Datum.nr ⟨2027, 2, 1⟩) = false ∧
    (z ⟨2026, 10, 1⟩).bevelMogelijk (Datum.nr ⟨2026, 11, 1⟩) (Datum.nr ⟨2027, 2, 2⟩) = false := by decide +kernel

/-! ## Bestuursdwang (art. 28b) -/

/-- Art. 28b: waarvoor Onze Minister een last onder bestuursdwang kan opleggen, naast bepalingen die een algemene maatregel van bestuur aanwijst. -/
@[artikel "28b"]
def art28b : List Bepaling := bepalingen!"24 lid 9; 28 lid 1; 28a lid 2"

/-- Art. 28b: de minister mag bestuursdwang gebruiken. -/
@[artikel "28b"]
def bestuursdwangMogelijk (artikel : Nummer) (lid : Option Nat) (aangewezenBijBesluit : Bool) : Bool := aangewezenBijBesluit || art28b.any (·.omvat artikel lid none)

/-- **Voor een genegeerd bevel is er bestuursdwang, voor een genegeerde eis niet.** De eis van art. 27 staat niet in art. 28b. -/
theorem bestuursdwang_bevelNietEis : bestuursdwangMogelijk nr!"28" (some 1) false = true ∧ bestuursdwangMogelijk nr!"28a" (some 2) false = true ∧
    ∀ l : Fin 7, bestuursdwangMogelijk nr!"27" (some l.1) false = false := by decide

/-! ## Zelf het werk neerleggen (art. 29) -/

/-- Een werknemer die ophoudt met werken (art. 29). -/
@[artikel "29" 1, artikel "29" 3, artikel "29" 4]
structure Werkonderbreking where
  /-- Lid 1: er is naar zijn redelijk oordeel ernstig gevaar voor personen. -/
  ernstigGevaar : Bool
  /-- Lid 1: het dreigt zo onmiddellijk dat een toezichthouder niet op tijd kan komen. -/
  toezichthouderTeLaat : Bool
  /-- Lid 3: de werkgever wist ervan, of de werknemer meldde het direct. -/
  gemeld : Bool
  /-- Lid 4: de toezichthouder heeft beslist: een bevel, of de verklaring dat er kan worden gewerkt. -/
  toezichthouderBesliste : Bool := false
  deriving DecidableEq, Repr

/-- Art. 29 lid 1 en 4: hij mag het werk onderbreken of de onderbreking voortzetten. -/
@[artikel "29" 1, artikel "29" 4]
def Werkonderbreking.bevoegd (w : Werkonderbreking) : Bool := w.ernstigGevaar && w.toezichthouderTeLaat && !w.toezichthouderBesliste

/-- Art. 29 lid 1: hij houdt recht op loon en wordt niet benadeeld. De melding van lid 3 is een eigen plicht; de wet verbindt aan verzuim geen verlies van loon. -/
@[artikel "29" 1]
def Werkonderbreking.loonEnBescherming (w : Werkonderbreking) : Bool := w.bevoegd

/-- Art. 29 lid 2: wie zegt dat het gevaar er redelijkerwijs niet was, moet dat bewijzen. -/
@[artikel "29" 2]
def Werkonderbreking.houdtStand (gesteldGeenGevaar bewezen : Bool) : Bool := !(gesteldGeenGevaar && bewezen)

/-- **Bij twijfel krijgt de werknemer zijn loon.** Kan de werkgever niet bewijzen dat het gevaar er niet was, dan blijft het bij het redelijke oordeel van de werknemer. -/
theorem onderbreking_bewijslast (g : Bool) : Werkonderbreking.houdtStand true false = true ∧ (Werkonderbreking.mk true true g false).loonEnBescherming = true := by
  cases g <;> decide

/-- **De beslissing van de inspecteur maakt een einde aan het eigen oordeel**, ook als de werknemer het er niet mee eens is. Beveelt de inspecteur stillegging, dan mag er op die grond niet worden gewerkt. -/
theorem onderbreking_eindigt (e t g : Bool) : (Werkonderbreking.mk e t g true).bevoegd = false ∧ (Stillegging.mk true .ernstigGevaar false false false).terecht = true := by
  simp [Werkonderbreking.bevoegd]; decide

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een eis komt van een bevoegde toezichthouder, noemt de regels en een termijn; op de laatste dag van de termijn is de werkgever nog op tijd. -/
theorem eis_elkeEis (b r w : Bool) (t : Nat) (v : Voorschrift) : (Eis.mk b r (some t) w).geldig = (b && r) ∧ (Eis.mk b r (some t) w).bindt v .werkgever t = false := by
  cases b <;> cases r <;> simp [Eis.geldig, Eis.bindt]

/-- Alleen een mondeling bevel heeft een bevestiging nodig. -/
theorem stillegging_vorm (b g : Bool) (r : Stillegreden) (e : Bool) : (Stillegging.mk g r e false b).vormInOrde = true ∧ (Stillegging.mk g r e true b).vormInOrde = b := by cases b <;> exact ⟨rfl, rfl⟩

/-- Bij een epidemie moet de werkgever ernstig tekortschieten; en zonder bevoegdheid is er geen bevel. -/
theorem stillegging_elkeEis (g n e m b : Bool) : (Stillegging.mk g (.epidemieA1 n) e m b).terecht = (g && n) ∧ (Stillegging.mk g .ernstigGevaar e m b).terecht = g := by cases g <;> cases n <;> exact ⟨rfl, rfl⟩

/-- Een bevel bij herhaling kan pas als de eerste overtreding is afgedaan en de nieuwe is vastgelegd. -/
theorem recidive_elkeEis (e v : Bool) (l : Bool) : let w := some (Datum.nr ⟨2025, 1, 1⟩)
    (Recidivezaak.mk w (if l then some (Datum.nr ⟨2026, 1, 1⟩) else none) e v).bevelMogelijk (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2026, 4, 1⟩) = (e && v && l) := by
  cases e <;> cases v <;> cases l <;> decide +kernel

/-- Het werk neerleggen mag alleen bij ernstig gevaar waarvoor de inspectie te laat zou komen. -/
theorem onderbreking_elkeEis (e t g b : Bool) : (Werkonderbreking.mk e t g b).bevoegd = true ↔ e = true ∧ t = true ∧ b = false := by cases e <;> cases t <;> cases g <;> cases b <;> decide

/-- Bewijst de werkgever dat er geen gevaar was, dan houdt de onderbreking geen stand. -/
theorem onderbreking_tegenbewijs (g b : Bool) : Werkonderbreking.houdtStand g b = false ↔ g = true ∧ b = true := by cases g <;> cases b <;> decide

/-- **De stukken over een bevel in art. 15a zijn precies die waarvoor art. 28b bestuursdwang toelaat.** Beide artikelen wijzen dezelfde leden aan. -/
theorem inzage_bestuursdwang (s : Inzagestuk) : bestuursdwangMogelijk s.plaats.1 s.plaats.2 false = true ↔ s = .stillegging ∨ s = .recidivebevel := by cases s <;> decide

/-- Een besluit kan bestuursdwang uitbreiden tot andere bepalingen. -/
theorem bestuursdwang_besluit (n : WetEconomischeDelicten.Nummer) (l : Option Nat) : bestuursdwangMogelijk n l true = true ∧ bestuursdwangMogelijk nr!"24" (some 9) false = true := ⟨rfl, by decide⟩

/-- Over elke eis aan de aanvullende bijstand (art. 14 lid 2) kan een eis tot naleving worden gesteld. -/
theorem bijstandseis_eisMogelijk (e : Bijstandseis) : eisMogelijk nr!"14" (some 2) (some e.letter) = true := by cases e <;> decide +kernel

end Wetgeving.Arbeidsomstandighedenwet
