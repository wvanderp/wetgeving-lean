import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Mededinging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding

/-!
# Burgerlijk Wetboek Boek 6: schade door een inbreuk op het mededingingsrecht (art. 6:193k onder b–f en 6:193l–6:193t)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De begrippen inbreuk, meerkosten en afnemer staan in `Mededinging.lean`. Art. 161a Rv regelt wat een besluit van de ACM in de schadezaak waard is.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Kartel en vermoeden van schade (art. 6:193k en 6:193l) -/

/-- Een samenwerking tussen ondernemingen (art. 6:193k onder d). -/
@[artikel "6:193k"]
structure Samenwerking where
  /-- Een overeenkomst of onderling afgestemde feitelijke gedraging. -/
  overeenkomstOfAfstemming : Bool
  /-- Het aantal betrokken concurrenten. -/
  concurrenten : Nat
  /-- Het doel is de concurrentie te coördineren of te beïnvloeden, zoals met prijzen, quota of verdeling van klanten. -/
  doelConcurrentieBeinvloeden : Bool
  norm : GeschondenNorm
  deriving DecidableEq, Repr

/-- Art. 6:193k onder d: een kartel: tussen twee of meer concurrenten. -/
@[artikel "6:193k"]
def Samenwerking.kartel (s : Samenwerking) : Bool := s.overeenkomstOfAfstemming && decide (2 ≤ s.concurrenten) && s.doelConcurrentieBeinvloeden

/-- Art. 6:193l: van een kartel dat een inbreuk vormt, wordt vermoed dat het schade veroorzaakt. `weerlegd`: de inbreukpleger bewijst dat er geen schade was. -/
@[artikel "6:193l"]
def Samenwerking.schadeVast (s : Samenwerking) (bewezen weerlegd : Bool) : Bool := bewezen || (s.kartel && s.norm.inbreuk && !weerlegd)

/-- **Bij een kartel hoeft de klant niet te bewijzen dát hij schade had, bij misbruik van een machtspositie wel.** Hoeveel de schade is, moet nog wel worden begroot. -/
theorem art6_193l_kartel : (Samenwerking.mk true 3 true .vweu101).schadeVast false false = true ∧ (Samenwerking.mk false 1 false .vweu102).schadeVast false false = false ∧ (Samenwerking.mk true 3 true .vweu101).schadeVast false true = false := by decide

/-- Wat een deelnemer aan een geheim kartel van een mededingingsautoriteit kreeg in ruil voor vrijwillige informatie (art. 6:193k onder e en f). -/
@[artikel "6:193k"]
inductive Clementie where
  | geen
  /-- Vrijwaring van de hele boete: dan is hij "ontvanger van immuniteit". -/
  | vrijwaring
  /-- Alleen een lagere boete. -/
  | vermindering
  deriving DecidableEq, Repr

@[artikel "6:193k"]
def Clementie.immuniteit (c : Clementie) : Bool := c == .vrijwaring

/-! ## Wie betaalt wie (art. 6:193m–6:193o) -/

/-- De benadeelde, gezien vanuit één inbreukpleger (art. 6:193m lid 2 en 4). -/
@[artikel "6:193m" 2, artikel "6:193m" 4]
inductive Benadeelde where
  | eigenAfnemer (soort : Afnemer)
  | eigenLeverancier
  /-- Bijvoorbeeld een klant van een ander kartellid. -/
  | ander
  deriving DecidableEq, Repr

/-- Eén onderneming die samen met andere een inbreuk pleegde (art. 6:193m). -/
@[artikel "6:193m" 1, artikel "6:193m" 2, artikel "6:193m" 3]
structure Inbreukpleger where
  /-- Een kleine of middelgrote onderneming volgens Aanbeveling 2003/361/EG. -/
  mkb : Bool := false
  /-- Lid 2 onder a: het marktaandeel was tijdens de inbreuk voortdurend minder dan 5%. -/
  marktaandeelOnderVijf : Bool := false
  /-- Lid 2 onder b: volledige aansprakelijkheid brengt haar levensvatbaarheid onherstelbaar in gevaar en ontneemt haar vermogen alle waarde. -/
  gaatErAanOnderdoor : Bool := false
  /-- Lid 3 onder a: leidende rol, of anderen aangezet. -/
  leidendeRol : Bool := false
  /-- Lid 3 onder b: eerder schuldig bevonden. -/
  eerderSchuldig : Bool := false
  clementie : Clementie := .geen
  deriving DecidableEq, Repr

/-- Lid 2 en 3: de kleine onderneming komt voor de beperking in aanmerking. -/
@[artikel "6:193m" 2, artikel "6:193m" 3]
def Inbreukpleger.beschermdMkb (i : Inbreukpleger) : Bool := i.mkb && i.marktaandeelOnderVijf && i.gaatErAanOnderdoor && !i.leidendeRol && !i.eerderSchuldig

/-- Art. 6:193m: is deze onderneming voor het geheel aansprakelijk jegens deze benadeelde? `anderenBetalenAlles`: volledige vergoeding is van de andere betrokken ondernemingen te krijgen. -/
@[artikel "6:193m" 1, artikel "6:193m" 2, artikel "6:193m" 3, artikel "6:193m" 4]
def Inbreukpleger.aansprakelijkJegens (i : Inbreukpleger) (b : Benadeelde) (anderenBetalenAlles : Bool) : Bool :=
  if !anderenBetalenAlles then true
  else if i.clementie.immuniteit then b != .ander
  else if i.beschermdMkb then (match b with | .eigenAfnemer _ => true | _ => false)
  else true

/-- **Wie het kartel verklikt, betaalt eerst alleen zijn eigen klanten en leveranciers.** Een lagere boete geeft dat voordeel niet. Kunnen de anderen niet betalen, dan is ook de verklikker voor alles aan te spreken. -/
theorem art6_193m_verklikker (a : Bool) : (Inbreukpleger.aansprakelijkJegens { clementie := .vrijwaring } .ander true = false ∧ Inbreukpleger.aansprakelijkJegens { clementie := .vrijwaring } .eigenLeverancier true = true) ∧
    Inbreukpleger.aansprakelijkJegens { clementie := .vermindering } .ander a = true ∧ Inbreukpleger.aansprakelijkJegens { clementie := .vrijwaring } .ander false = true := by cases a <;> decide

/-- **Een klein bedrijf dat aan het kartel meedeed, is van zijn eigen leveranciers af, een verklikker niet**: lid 2 noemt alleen afnemers, lid 4 ook leveranciers. Nam het kleine bedrijf het voortouw, dan geldt geen beperking. -/
theorem art6_193m_leverancier : let klein : Inbreukpleger := { mkb := true, marktaandeelOnderVijf := true, gaatErAanOnderdoor := true }
    klein.aansprakelijkJegens .eigenLeverancier true = false ∧ klein.aansprakelijkJegens (.eigenAfnemer .indirect) true = true ∧ ({ klein with leidendeRol := true } : Inbreukpleger).aansprakelijkJegens .ander true = true := by decide

/-- Art. 6:193n: wat een ontvanger van immuniteit onderling bijdraagt aan de schade van de afnemers en leveranciers van de anderen: naar zijn aandeel, maar hoogstens de schade van zijn eigen afnemers en leveranciers. -/
@[artikel "6:193n"]
def art6_193n_bijdrage (naarAandeel schadeEigenKring : Nat) : Nat := min naarAandeel schadeEigenKring

/-- **De verklikker kan ook door zijn oude kartelgenoten niet kaal worden geplukt.** Zijn aandeel volgt art. 6:102; hier is dat € 50.000 van € 100.000, maar zijn eigen klanten leden maar € 20.000 schade. -/
theorem art6_193n_begrensd : (art6_102_onderling 100000 [1, 1]).map (art6_193n_bijdrage · 20000) = [20000, 20000] ∧ ∀ a e, art6_193n_bijdrage a e ≤ e := ⟨by decide, fun a e => Nat.min_le_right a e⟩

/-- Een schikking tussen een benadeelde en één inbreukpleger (art. 6:193o). -/
@[artikel "6:193o" 1, artikel "6:193o" 2, artikel "6:193o" 3, artikel "6:193o" 4]
structure Kartelschikking where
  /-- De hele schade van deze benadeelde. -/
  schade : Nat
  /-- Het aandeel van de schikkende inbreukpleger daarin. -/
  aandeel : Nat
  /-- Lid 4: de schikking sluit de terugval van lid 3 uitdrukkelijk uit. -/
  terugvalUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Lid 1: wat na de schikking overblijft, voor de anderen. Niet het betaalde bedrag gaat eraf, maar het hele aandeel. -/
@[artikel "6:193o" 1, artikel "6:193o" 2]
def Kartelschikking.rest (k : Kartelschikking) : Nat := k.schade - k.aandeel

/-- Lid 2–4: wat de benadeelde nog bij de schikkende partij kan halen: alleen wat de anderen niet kunnen betalen, en niets als dat is uitgesloten. De anderen kunnen van hem geen bijdrage vragen. -/
@[artikel "6:193o" 2, artikel "6:193o" 3, artikel "6:193o" 4]
def Kartelschikking.nogBijSchikker (k : Kartelschikking) (betaaldDoorAnderen : Nat) : Nat := if k.terugvalUitgesloten then 0 else k.rest - betaaldDoorAnderen

/-- **Wie te goedkoop schikt, draagt het verschil zelf.** Schade € 100.000, aandeel van de schikker € 40.000, geschikt voor € 10.000: bij de anderen is € 60.000 te halen, niet € 90.000. Gaan zij failliet, dan is de schikker voor die € 60.000 weer aan
zet. -/
theorem art6_193o_teGoedkoop : let k : Kartelschikking := ⟨10000000, 4000000, false⟩
    k.rest = 6000000 ∧ k.nogBijSchikker 6000000 = 0 ∧ k.nogBijSchikker 0 = 6000000 ∧ ({ k with terugvalUitgesloten := true } : Kartelschikking).nogBijSchikker 0 = 0 := by decide

/-! ## Doorberekenen (art. 6:193p en 6:193q) -/

/-- Art. 6:193p: slaagt het verweer dat de meerkosten zijn doorberekend, dan blijft voor deze benadeelde over wat hij zelf droeg. -/
@[artikel "6:193p"]
def art6_193p_eigenMeerkosten (meerkosten doorberekend : Nat) (verweerGevoerd : Bool) : Nat := if verweerGevoerd then meerkosten - doorberekend else meerkosten

/-- Wat een indirecte afnemer aantoont (art. 6:193q). -/
@[artikel "6:193q"]
structure Doorberekeningsbewijs where
  /-- a -/ inbreuk : Bool
  /-- b: de inbreuk gaf meerkosten voor de directe afnemer. -/
  meerkostenDirecteAfnemer : Bool
  /-- c: hij kocht de goederen of diensten van de inbreuk, of iets waarin zij zijn verwerkt. -/
  kochtBetrokkenProduct : Bool
  deriving DecidableEq, Repr

/-- Art. 6:193q: wordt vermoed dat aan hem is doorberekend? -/
@[artikel "6:193q"]
def Doorberekeningsbewijs.vermoeden (b : Doorberekeningsbewijs) (koper : Afnemer) : Bool := koper == .indirect && b.inbreuk && b.meerkostenDirecteAfnemer && b.kochtBetrokkenProduct

/-- **Dezelfde euro wordt niet twee keer vergoed.** Wat de winkel doorberekende, haalt de klant; samen krijgen zij nooit meer dan de meerkosten, als het verweer wordt gevoerd. -/
theorem art6_193p_nietDubbel (m d : Nat) (h : d ≤ m) : art6_193p_eigenMeerkosten m d true + d = m ∧ art6_193p_eigenMeerkosten m d false = m := by
  simp [art6_193p_eigenMeerkosten, Nat.sub_add_cancel h]

/-- **De bierdrinker hoeft de boeken van de supermarkt niet te kennen om doorberekening aannemelijk te maken.** De supermarkt zelf, als directe afnemer, heeft dit vermoeden niet nodig. -/
theorem art6_193q_bierdrinker : (Doorberekeningsbewijs.mk true true true).vermoeden (art6_193k_afnemer 1) = true ∧ (Doorberekeningsbewijs.mk true true true).vermoeden (art6_193k_afnemer 0) = false ∧ (Doorberekeningsbewijs.mk true false true).vermoeden (art6_193k_afnemer 1) = false := by decide

/-! ## Aanhouden en verjaren (art. 6:193r–6:193t) -/

/-- Art. 6:193r: mag de rechter de zaak tot en met deze dag aanhouden? Alleen als partijen buiten de rechter om over deze vordering praten, en ten hoogste twee jaar. -/
@[artikel "6:193r"]
def art6_193r_magAanhouden (buitengerechtelijkOverleg : Bool) (aangehoudenOp tot : Dag) : Bool := buitengerechtelijkOverleg && decide (tot ≤ jarenLater aangehoudenOp 2)

/-- Een vordering tot vergoeding van kartelschade in de tijd (art. 6:193s). -/
@[artikel "6:193s"]
structure Kartelvordering where
  /-- De dag waarop de inbreuk is stopgezet; `none` zolang zij duurt. -/
  gestopt : Option Dag
  /-- De dag waarop de benadeelde de inbreuk, zijn schade en de aansprakelijke kende of geacht kan worden te kennen. -/
  bekend : Option Dag
  deriving DecidableEq, Repr

/-- Art. 6:193s: de laatste dag: vijf jaar nadat de inbreuk is gestopt én de benadeelde alles weet, en in elk geval twintig jaar na het einde van de inbreuk. -/
@[artikel "6:193s"]
def Kartelvordering.laatsteDag (k : Kartelvordering) : Option Dag := k.gestopt.bind fun s =>
  eersteTermijn (k.bekend.map fun b => { feit := max s b, jaren := 5 }) (some { feit := s, jaren := 20 })

/-- **Zolang het kartel draait, verjaart er niets**, ook niet voor wie het al jaren weet. Bij een gewone schadevordering (art. 3:310 lid 1) loopt de termijn dan wel. -/
theorem art6_193s_lopendKartel (b g : Dag) : (Kartelvordering.mk none (some b)).laatsteDag = none ∧ (Vordering.schade (some b) g).laatsteDag ≠ none ∧
    (Kartelvordering.mk (some (Datum.nr ⟨2020, 3, 1⟩)) (some (Datum.nr ⟨2015, 1, 1⟩))).laatsteDag = some (Datum.nr ⟨2025, 3, 1⟩) := by
  refine ⟨rfl, by simp [Vordering.laatsteDag, Vordering.korteTermijn, Vordering.langeTermijn, eersteTermijn, eerste], by decide +kernel⟩

/-- Hoe een procedure buiten de rechter om eindigt (art. 6:193t lid 1). -/
@[artikel "6:193t" 1]
inductive EindeOverleg where
  /-- Mediation: een partij of de mediator deelt schriftelijk aan de andere partij mee dat zij is geëindigd. -/
  | schriftelijkeMededeling (op : Dag)
  /-- Mediation: zes maanden lang verrichtte geen partij een handeling. -/
  | stilte (laatsteHandeling : Dag)
  /-- Een andere procedure eindigt op deze dag. -/
  | anders (op : Dag)
  deriving DecidableEq, Repr

@[artikel "6:193t" 1]
def EindeOverleg.op : EindeOverleg → Dag
  | .schriftelijkeMededeling d | .anders d => d
  | .stilte d => Kalender.maandenLater d 6

/-- Art. 6:193t lid 1 met art. 3:320: het overleg is een verlengingsgrond, alleen tussen de partijen die eraan deelnemen. `einde`: `none` zolang het duurt. -/
@[artikel "6:193t" 1]
def overlegVerlengt (beideDeelnemer : Bool) (van : Dag) (einde : Option EindeOverleg) : List Verlenging :=
  if beideDeelnemer then [{ grond := .buitengerechtelijkOverleg, van := van, tot := einde.map (·.op) }] else []

/-- Art. 6:193t lid 2: een onderzoek of procedure van een mededingingsautoriteit verlengt de termijn, vanaf de dag na haar afloop, met de duur tot de definitieve beslissing (of het andere einde) en nog een jaar. Alleen als de procedure begon voordat de
termijn voorbij was. -/
@[artikel "6:193t" 2]
def art6_193t_lid2_laatsteDag (gewoon procedureVan definitief : Dag) : Dag := if procedureVan ≤ gewoon then termijnEinde (gewoon + (definitief - procedureVan)) 1 else gewoon

/-- **Praten en onderzoeken stopt de klok.** Mediation die op 1 maart 2026 met een brief eindigt, geeft tijd tot 1 september 2026; tegenover een kartellid dat niet meedeed, verandert er niets. Een onderzoek van precies een jaar geeft twee jaar
extra. -/
theorem art6_193t_klok : verlengMet (overlegVerlengt true (Datum.nr ⟨2025, 6, 1⟩) (some (.schriftelijkeMededeling (Datum.nr ⟨2026, 3, 1⟩)))) (Datum.nr ⟨2025, 12, 1⟩) = some (Datum.nr ⟨2026, 9, 1⟩) ∧
    verlengMet (overlegVerlengt false (Datum.nr ⟨2025, 6, 1⟩) none) (Datum.nr ⟨2025, 12, 1⟩) = some (Datum.nr ⟨2025, 12, 1⟩) ∧
    art6_193t_lid2_laatsteDag (Datum.nr ⟨2025, 12, 1⟩) (Datum.nr ⟨2022, 1, 1⟩) (Datum.nr ⟨2023, 1, 1⟩) = Datum.nr ⟨2027, 12, 1⟩ ∧ (EindeOverleg.stilte (Datum.nr ⟨2025, 9, 1⟩)).op = Datum.nr ⟨2026, 3, 1⟩ := by decide +kernel

/-- **De rechter kan twee jaar wachten op overleg, en in die tijd verjaart er tussen deze partijen niets.** -/
theorem art6_193r_metVerlenging (v : Dag) (e : Dag) (h : v ≤ e) : art6_193r_magAanhouden true v (jarenLater v 2) = true ∧ art6_193r_magAanhouden false v v = false ∧ verlengMet (overlegVerlengt true v none) e = none := by
  simp [art6_193r_magAanhouden, overlegVerlengt, verlengMet, Verlenging.verleng, Verlengingsgrond.geldt, Verlenging.einde, h]

/-- **Twee concurrenten zijn genoeg voor een kartel, één niet**, en afstemming zonder dat doel, of een doel zonder afstemming, ook niet. -/
theorem art6_193k_kartel : (Samenwerking.mk true 2 true .vweu101).kartel = true ∧ (Samenwerking.mk true 1 true .vweu101).kartel = false ∧ (Samenwerking.mk false 2 true .vweu101).kartel = false ∧ (Samenwerking.mk true 2 false .vweu101).kartel = false := by decide

/-- **Wie nooit iets van het kartel merkt, is na twintig jaar te laat** (art. 6:193s). -/
theorem art6_193s_twintig : (Kartelvordering.mk (some (Datum.nr ⟨2020, 3, 1⟩)) none).laatsteDag = some (Datum.nr ⟨2040, 3, 1⟩) := by decide +kernel

/-- **Een onderzoek dat op de laatste dag van de termijn begint, verlengt haar nog; een dag later niet meer** (art. 6:193t lid 2). -/
theorem art6_193t_lid2_opTijd : let e := Datum.nr ⟨2025, 12, 1⟩
    art6_193t_lid2_laatsteDag e e e = Datum.nr ⟨2026, 12, 1⟩ ∧ art6_193t_lid2_laatsteDag e (e + 1) (e + 9) = e := by decide +kernel

end Wetgeving.BurgerlijkWetboek
