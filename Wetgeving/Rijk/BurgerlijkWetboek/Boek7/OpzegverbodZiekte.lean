import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidWerknemer
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagBegrippen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: niet opzeggen tijdens ziekte (art. 7:670 lid 1 en 11 en 7:670a lid 1)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De andere opzegverboden staan in `Opzegverboden.lean`. Art. 7:669 lid 3 onder b rekent met dezelfde termijn (`Ziekteverloop.termijnVerstreken`).

**Lezingen.**
1. *Twee jaren en zes weken.* Wat is verstreken, blijkt uit de dagen ongeschiktheid vóór de dag van opzegging. De twee jaren zijn zoveel dagen als er in de twee jaar vanaf de eerste ongeschikte dag zitten; een onderbreking of dagen die niet meetellen, schuiven het einde op. Zes weken zijn 42 dagen. Andere lezing: 104 weken, zoals in art. 7:629.
2. *Zes weken na de AOW-leeftijd.* Wie al eerder ziek was, krijgt vanaf die leeftijd nog zes weken, maar niet meer dan twee jaren in totaal. De dag waarop hij de leeftijd bereikt, telt mee. Andere lezing: ook de weken van voor die dag tellen voor de zes mee, zodat de werkgever meestal meteen kan opzeggen.
3. *Het totale tijdvak van twee jaren.* De verlenging van lid 11 werkt daarin niet door: zij geldt voor "de termijn van twee jaren, bedoeld in lid 1, onderdeel a". Andere lezing: wel.
4. *Dezelfde oorzaak.* De zin die begint met "tenzij" hoort bij ziekte rond het verlof, zoals art. 23 lid 3 WIA het uitschrijft. Bij een onderbreking van minder dan vier weken doet de oorzaak er niet toe. Andere lezing: ook dan telt een andere oorzaak niet mee.
5. *Dagen die niet meetellen.* Ongeschiktheid door zwangerschap vóór het verlof en ongeschiktheid tijdens het verlof tellen niet mee en vormen ook geen schakel tussen twee ziekteperioden. Ongeschiktheid door de zwangerschap of de bevalling na het verlof telt wel mee. Hoort zij bij een nieuwe zwangerschap, dan blijkt dat uit het nieuwe verlof, ook als dat nog moet beginnen.
6. *Nadat het verzoek is ontvangen (onder b).* Vanaf de dag na de ontvangst. Het gaat om de ononderbroken ongeschiktheid van nu: het samentellen is alleen voor "de termijn, bedoeld in onderdeel a". Andere lezing: wie binnen vier weken opnieuw ziek wordt, was al ziek.
7. *Verlenging (lid 11).* De onderdelen a, b en c tellen bij elkaar op. Zolang de aanvraag nog niet is gedaan, loopt de vertraging door.
8. *Zonder deugdelijke grond weigeren (7:670a lid 1).* De tekst zet alleen onderdeel a buiten toepassing, en dat is juist de uitzondering op het verbod. Bedoeld is het verbod zelf (`art7_670a_lid1_verkeerdOnderdeel`). Of de weigeraar de AOW-leeftijd heeft, volgt uit zijn ziekteverloop en de dag van opzegging, niet uit wat bij de weigering is ingevuld.

**Invoer.** De dag waarop de werknemer de AOW-leeftijd bereikt. De dagen van het zwangerschaps- en bevallingsverlof: de Wet arbeid en zorg staat niet in Lean. De uiterste dag voor de WIA-aanvraag en de tijdvakken die het UWV vaststelt. Of de werkgever de loonstop op tijd meldde (art. 7:629 lid 7).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Verlof en ziekte in de tijd -/

/-- Het zwangerschaps- en bevallingsverlof rond één bevalling (art. 3:1 lid 2, 3 en 6 Wet arbeid en zorg). -/
@[artikel "7:670" 1, artikel "7:670" 2, artikel "7:670a" 2, artikel "7:670a" 3]
structure Kraamverlof where
  /-- De eerste dag van het zwangerschapsverlof. -/
  van : Dag
  /-- De dag van de bevalling: de laatste dag van het zwangerschapsverlof. -/
  bevallen : Option Dag := none
  /-- De laatste dag van het bevallingsverlof; `none`: nog niet bekend. -/
  totEnMet : Option Dag := none
  /-- Het deel van het bevallingsverlof dat na opdeling later is opgenomen: per tijdvak de eerste en de laatste dag. -/
  later : List (Dag × Dag) := []
  deriving DecidableEq, Repr

/-- Geniet de werkneemster op dag `op` zwangerschaps- of bevallingsverlof? -/
@[artikel "7:670" 1, artikel "7:670a" 2, artikel "7:670a" 3]
def Kraamverlof.geniet (v : Kraamverlof) (op : Dag) : Bool :=
  (decide (v.van ≤ op) && v.totEnMet.all (op ≤ ·)) || v.later.any fun (a, b) => decide (a ≤ op) && decide (op ≤ b)

/-- Geniet zij op dag `op` bevallingsverlof? Dat begint op de dag na de bevalling. -/
@[artikel "7:670" 2]
def Kraamverlof.genietBevallingsverlof (v : Kraamverlof) (op : Dag) : Bool := v.bevallen.any (· < op) && v.geniet op

/-- De tijdvakken van het verlof tot en met dag `op`. -/
@[artikel "7:670" 1]
def Kraamverlof.tijdvakken (v : Kraamverlof) (op : Dag) : List (Dag × Dag) := (v.van, v.totEnMet.getD (max v.van op)) :: v.later

/-- Waardoor iemand ongeschikt is tot werken, voor zover art. 7:670 lid 1 en 2 dat onderscheidt. -/
@[artikel "7:670" 1, artikel "7:670" 2]
inductive Ongeschiktheidsoorzaak where
  /-- "ten gevolge van zwangerschap". Alleen "voorafgaand aan het zwangerschapsverlof" telt zij niet mee; begint zij na het verlof, dan is zij hetzelfde als `bevalling`. -/
  | zwangerschap
  /-- Na het verlof: zij "haar oorzaak vindt in de bevalling of de daaraan voorafgaande zwangerschap". -/
  | bevalling
  /-- Iets anders. Hetzelfde nummer: zij kan redelijkerwijs geacht worden voort te vloeien uit dezelfde oorzaak. -/
  | ander (nummer : Nat)
  deriving DecidableEq, Repr

/-- Een ononderbroken tijd waarin de werknemer "ongeschikt is tot het verrichten van zijn arbeid wegens ziekte". -/
@[artikel "7:670" 1]
structure Ongeschiktheidsperiode where
  van : Dag
  /-- De laatste dag; `none`: zij duurt voort. -/
  totEnMet : Option Dag := none
  oorzaak : Ongeschiktheidsoorzaak := .ander 0
  deriving DecidableEq, Repr

/-- Waarmee de termijn van twee jaren wordt verlengd (art. 7:670 lid 11). Aantallen in dagen. -/
@[artikel "7:670" 11]
structure Ziekteverlenging where
  /-- a: tot en met welke dag de WIA-aanvraag volgens art. 64 WIA kon worden gedaan; `none`: er hoefde geen aanvraag te komen. -/
  aanvraagUiterlijk : Option Dag := none
  /-- a: de dag waarop zij is gedaan; `none`: nog niet. -/
  aanvraagGedaan : Option Dag := none
  /-- b: de verlenging van de wachttijd op grond van art. 19 lid 7 WAO. -/
  wachttijdWao : Nat := 0
  /-- c: het tijdvak van art. 24 lid 1 WIA, op gezamenlijk verzoek. -/
  gezamenlijkWia : Nat := 0
  /-- c: het tijdvak van art. 25 lid 9 WIA, omdat de werkgever tekortschoot. -/
  tekortkomingWia : Nat := 0
  /-- c: het tijdvak van art. 71a lid 9 WAO, omdat de werkgever tekortschoot. -/
  tekortkomingWao : Nat := 0
  deriving DecidableEq, Repr

vereist WetWerkEnInkomenNaarArbeidsvermogen art "64" lid 3 voor Ziekteverlenging omdat "art. 7:670 lid 11 onder a: wanneer de aanvraag uiterlijk moet worden gedaan"
vereist WetWerkEnInkomenNaarArbeidsvermogen art "24" lid 1 voor Ziekteverlenging omdat "art. 7:670 lid 11 onder c: het verlengde tijdvak op gezamenlijk verzoek"
vereist WetWerkEnInkomenNaarArbeidsvermogen art "25" lid 9 voor Ziekteverlenging omdat "art. 7:670 lid 11 onder c: het verlengde tijdvak als de werkgever tekortschoot"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "19" lid 7 voor Ziekteverlenging omdat "art. 7:670 lid 11 onder b: de verlengde wachttijd"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "71a" lid 9 voor Ziekteverlenging omdat "art. 7:670 lid 11 onder c: het tijdvak als de werkgever tekortschoot"

/-- Art. 7:670 lid 11: met hoeveel dagen de twee jaren zijn verlengd, zoals het er op dag `op` voor staat. -/
@[artikel "7:670" 11]
def Ziekteverlenging.dagen (v : Ziekteverlenging) (op : Dag) : Nat :=
  (v.aanvraagUiterlijk.elim 0 fun u => v.aanvraagGedaan.getD op - u) + v.wachttijdWao + v.gezamenlijkWia + v.tekortkomingWia + v.tekortkomingWao

/-- Het ziekteverloop van een werknemer. De perioden staan op volgorde en overlappen niet. -/
@[artikel "7:670" 1, artikel "7:670" 11]
structure Ziekteverloop where
  perioden : List Ongeschiktheidsperiode := []
  verloven : List Kraamverlof := []
  /-- De dag waarop hij de AOW-leeftijd bereikt of bereikte; `none`: voorlopig niet. -/
  aow : Option Dag := none
  verlenging : Ziekteverlenging := {}
  deriving DecidableEq, Repr

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Ziekteverloop omdat "art. 7:670 lid 1 onder a: de pensioengerechtigde leeftijd"

/-! ## Perioden samentellen (art. 7:670 lid 1, derde en vierde zin) -/

/-- Een deel van een ziekteperiode dat helemaal binnen of helemaal buiten het verlof valt. -/
@[artikel "7:670" 1]
structure Ziektestuk where
  van : Dag
  tot : Dag
  oorzaak : Ongeschiktheidsoorzaak
  /-- Wordt het "in aanmerking genomen"? -/
  telt : Bool
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 1, derde zin: knip een stuk langs de tijdvakken van verlof. Wat tijdens verlof valt, telt niet; ongeschiktheid door zwangerschap die na het verlof doorloopt, heet vanaf dan door de bevalling. -/
@[artikel "7:670" 1]
def Ziektestuk.knip : List (Dag × Dag) → Ziektestuk → List Ziektestuk
  | [], s => [s]
  | (a, b) :: rest, s =>
    if s.tot < a || b < s.van then Ziektestuk.knip rest s else
      (if s.van < a then Ziektestuk.knip rest { s with tot := a - 1 } else []) ++
      { s with van := max a s.van, tot := min b s.tot, telt := false } ::
      (if b < s.tot then
        Ziektestuk.knip rest { s with van := b + 1, telt := true, oorzaak := if s.oorzaak == .zwangerschap then .bevalling else s.oorzaak } else [])

/-- Art. 7:670 lid 1, derde zin: is deze ongeschiktheid door zwangerschap pas begonnen na het verlof, en niet "voorafgaand aan" een volgend verlof? -/
@[artikel "7:670" 1]
def Ziekteverloop.zwangerNaVerlof (z : Ziekteverloop) (p : Ongeschiktheidsperiode) : Bool :=
  p.oorzaak == .zwangerschap && z.verloven.any (fun v => v.totEnMet.any (· < p.van)) && !z.verloven.any (p.van < ·.van)

/-- De ziekte tot en met dag `op`, in stukken. -/
@[artikel "7:670" 1]
def Ziekteverloop.stukken (z : Ziekteverloop) (op : Dag) : List Ziektestuk :=
  (z.perioden.filter (·.van ≤ op)).flatMap fun p => let oorzaak := if z.zwangerNaVerlof p then .bevalling else p.oorzaak
    Ziektestuk.knip (z.verloven.flatMap (·.tijdvakken op)) ⟨p.van, min op (p.totEnMet.getD op), oorzaak, oorzaak != .zwangerschap⟩

/-- "een onderbreking van minder dan vier weken": hoogstens zoveel dagen ertussen. -/
@[artikel "7:670" 1]
def langsteZiekteonderbreking : Nat := 27

/-- Art. 7:670 lid 1, vierde zin: worden deze twee stukken samengeteld? Bij een korte onderbreking altijd; rond het verlof alleen als zij er direct op aansluiten en uit dezelfde oorzaak komen. -/
@[artikel "7:670" 1]
def Ziektestuk.sluitAan (verlof : List (Dag × Dag)) (eerder later : Ziektestuk) : Bool :=
  decide (later.van ≤ eerder.tot + 1 + langsteZiekteonderbreking) ||
    (eerder.oorzaak == later.oorzaak && verlof.any fun (a, b) => eerder.tot + 1 == a && b + 1 == later.van)

/-- De samengetelde ongeschiktheid waarin de werknemer op dag `op` zit, met als laatste het stuk van die dag. Leeg: hij is dan niet ongeschikt. -/
@[artikel "7:670" 1]
def Ziekteverloop.reeks (z : Ziekteverloop) (op : Dag) : List Ziektestuk :=
  let stukken := z.stukken op
  match stukken.find? (·.tot == op) with
  | none => []
  | some nu => (stukken.filter fun s => s.telt && decide (s.tot < nu.van)).foldr
      (fun s rij => if rij.head?.any (s.sluitAan (z.verloven.flatMap (·.tijdvakken op))) then s :: rij else rij) [nu]

/-- Het aantal dagen dat meetelt, vanaf dag `vanaf` en vóór dag `op`. -/
@[artikel "7:670" 1]
def geteldeZiektedagen (reeks : List Ziektestuk) (vanaf op : Dag) : Nat :=
  ((reeks.filter (·.telt)).map fun s => min (s.tot + 1) op - max vanaf s.van).sum

/-- Hoeveel dagen twee jaren duren die op dag `van` beginnen. -/
@[artikel "7:670" 1]
def tweeJarenInDagen (van : Dag) : Nat := termijnEinde (van - 1) 2 + 1 - van

/-- Art. 7:670 lid 1 onder a: "zes weken". -/
@[artikel "7:670" 1]
def zesWekenInDagen : Nat := 42

/-- Art. 7:670 lid 1 onder a, tweede zin, en lid 11: heeft de ongeschiktheid van dag `op` lang genoeg geduurd? Ook "de periode, bedoeld in artikel 670, leden 1 en 11", van art. 7:669 lid 3 onder b. -/
@[artikel "7:670" 1, artikel "7:670" 11, artikel "7:669" 3]
def Ziekteverloop.termijnVerstreken (z : Ziekteverloop) (op : Dag) : Bool :=
  let reeks := z.reeks op
  match reeks.head? with
  | none => false
  | some eerste =>
    let totaal := geteldeZiektedagen reeks 0 op
    let tweeJaar := tweeJarenInDagen eerste.van
    match z.aow.filter (· ≤ op) with
    | none => decide (tweeJaar + z.verlenging.dagen op ≤ totaal)
    | some aow => decide (zesWekenInDagen ≤ geteldeZiektedagen reeks aow op) || (decide (eerste.van < aow) && decide (tweeJaar ≤ totaal))

/-! ## Het verbod (art. 7:670 lid 1) -/

/-- De eerste dag van de ononderbroken ongeschiktheid van dag `op`; `none`: hij is dan niet ongeschikt. -/
@[artikel "7:670" 1]
def Ziekteverloop.aanvang (z : Ziekteverloop) (op : Dag) : Option Dag :=
  (z.perioden.filter (·.van ≤ op)).foldr (fun p d => match d with
    | none => if p.totEnMet.all (op ≤ ·) then some p.van else none
    | some d => if p.totEnMet == some (d - 1) then some p.van else some d) none

/-- Begon de ongeschiktheid van dag `op` "nadat" een verzoek is ontvangen? Bij art. 7:670 lid 1 onder b het verzoek om toestemming aan het UWV of de commissie. `none`: er is geen verzoek. -/
@[artikel "7:670" 1]
def Ziekteverloop.begonnenNa (z : Ziekteverloop) (op : Dag) (ontvangen : Option Dag) : Bool := (z.aanvang op).any fun a => ontvangen.any (· < a)

/-- Art. 7:670 lid 1: kan de werkgever op dag `op` niet opzeggen wegens de ongeschiktheid van de werknemer? `verzoekOntvangen`: de dag waarop het UWV of de commissie het verzoek om toestemming kreeg. -/
@[artikel "7:670" 1]
def art7_670_lid1_verbod (z : Ziekteverloop) (op : Dag) (verzoekOntvangen : Option Dag) : Bool :=
  (z.aanvang op).isSome && !z.termijnVerstreken op && !z.begonnenNa op verzoekOntvangen

/-- Iemand die vanaf `van` ziek is. -/
def voorbeeldZiek (van : Datum) : Ziekteverloop := { perioden := [{ van := van.nr }] }

/-- **Wie op 1 januari 2024 ziek werd, is tot en met 31 december 2025 beschermd.** Wie niet ziek is of al beter is, heeft deze bescherming niet. Een schrikkeldag als eerste ziektedag maakt geen verschil: de twee jaren lopen dan tot en met 28 februari. -/
theorem art7_670_lid1_tweeJaren : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2024, 1, 1⟩ = true ∧ v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2025, 12, 31⟩ = true ∧ v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2026, 1, 1⟩ = false ∧ v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2023, 12, 31⟩ = false ∧
    v (voorbeeldZiek ⟨2024, 2, 29⟩) ⟨2026, 2, 28⟩ = true ∧ v (voorbeeldZiek ⟨2024, 2, 29⟩) ⟨2026, 3, 1⟩ = false ∧ v {} ⟨2026, 1, 1⟩ = false ∧
    v { perioden := [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 1, 31⟩) }] } ⟨2026, 1, 31⟩ = true ∧ v { perioden := [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 1, 31⟩) }] } ⟨2026, 2, 1⟩ = false := by decide +kernel

/-- **Ziek worden nadat de ontslagaanvraag binnen is, helpt niet.** Op dezelfde dag ziek worden wel. Dat geldt ook als hij kort daarvoor al ziek was geweest: samentellen is alleen voor de twee jaren. Loopt de ziekte van voor de aanvraag door met een andere oorzaak, dan begon zij eerder. -/
theorem art7_670_lid1_naAanvraag : let v (z : Ziekteverloop) (ontvangen : Datum) := art7_670_lid1_verbod z (Datum.nr ⟨2026, 7, 1⟩) (some ontvangen.nr)
    let weer (o : Ongeschiktheidsoorzaak) (van : Datum) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2026, 5, 1⟩, totEnMet := some (Datum.nr ⟨2026, 5, 31⟩) }, { van := van.nr, oorzaak := o }] }
    v (voorbeeldZiek ⟨2026, 6, 10⟩) ⟨2026, 6, 9⟩ = false ∧ v (voorbeeldZiek ⟨2026, 6, 10⟩) ⟨2026, 6, 10⟩ = true ∧ v (weer (.ander 0) ⟨2026, 6, 10⟩) ⟨2026, 6, 5⟩ = false ∧ v (weer (.ander 1) ⟨2026, 6, 1⟩) ⟨2026, 5, 20⟩ = true := by decide +kernel

/-- **Na de AOW-leeftijd is het opzegverbod zes weken.** Wie al ziek was, houdt vanaf die dag nog zes weken, maar nooit meer dan twee jaren in totaal. Wie pas daarna ziek wordt, heeft alleen zes weken. -/
theorem art7_670_lid1_aow : let v (ziek aow op : Datum) := art7_670_lid1_verbod { voorbeeldZiek ziek with aow := some aow.nr } op.nr none
    v ⟨2026, 3, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 7, 12⟩ = true ∧ v ⟨2026, 3, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 7, 13⟩ = false ∧
    v ⟨2024, 7, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 6, 30⟩ = true ∧ v ⟨2024, 7, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 7, 1⟩ = false ∧
    v ⟨2026, 8, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 9, 11⟩ = true ∧ v ⟨2026, 8, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 9, 12⟩ = false ∧
    v ⟨2026, 3, 1⟩ ⟨2027, 1, 1⟩ ⟨2026, 7, 13⟩ = true := by decide +kernel

/-- Twee perioden van ziekte: van 1 januari 2024 tot en met 30 juni 2024, en opnieuw vanaf `weer` met oorzaak `o`. -/
def voorbeeldTweemaalZiek (weer : Datum) (o : Ongeschiktheidsoorzaak) : Ziekteverloop :=
  { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some (Datum.nr ⟨2024, 6, 30⟩) }, { van := weer.nr, oorzaak := o }] }

/-- **Een kleine vier weken beter zijn breekt de twee jaren niet, maar schuift ze op.** Met 27 dagen ertussen eindigen zij 27 dagen later, welke ziekte het ook is. Met 28 dagen ertussen begint de telling opnieuw. -/
theorem art7_670_lid1_onderbreking : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    v (voorbeeldTweemaalZiek ⟨2024, 7, 28⟩ (.ander 1)) ⟨2026, 1, 27⟩ = true ∧ v (voorbeeldTweemaalZiek ⟨2024, 7, 28⟩ (.ander 1)) ⟨2026, 1, 28⟩ = false ∧
    v (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 1, 29⟩ = true ∧ v (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 7, 28⟩ = true ∧ v (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 7, 29⟩ = false := by decide +kernel

/-- Een werkneemster die ziek is van 1 januari tot en met `tot` 2024, met verlof van 1 april tot en met 21 juli en een bevalling op 12 mei, en die na het verlof weer ziek is vanaf `weer` door oorzaak `o`. -/
def voorbeeldZiekRondVerlof (tot weer : Datum) (o : Ongeschiktheidsoorzaak) : Ziekteverloop :=
  { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some tot.nr }, { van := weer.nr, oorzaak := o }], verloven := [{ van := Datum.nr ⟨2024, 4, 1⟩, bevallen := some (Datum.nr ⟨2024, 5, 12⟩), totEnMet := some (Datum.nr ⟨2024, 7, 21⟩) }] }

/-- **Sluit ziekte door dezelfde oorzaak precies aan op het verlof, dan tellen de maanden van ervoor mee, maar het verlof zelf niet.** De twee jaren eindigen dan 112 dagen later: zo lang duurde het verlof. Bij een andere oorzaak, of met een dag ertussen, begint de telling na het verlof. -/
theorem art7_670_lid1_rondVerlof : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    let z := voorbeeldZiekRondVerlof ⟨2024, 3, 31⟩ ⟨2024, 7, 22⟩
    v (z (.ander 0)) ⟨2026, 4, 22⟩ = true ∧ v (z (.ander 0)) ⟨2026, 4, 23⟩ = false ∧ v (z (.ander 1)) ⟨2026, 7, 21⟩ = true ∧ v (z (.ander 1)) ⟨2026, 7, 22⟩ = false ∧
    v (voorbeeldZiekRondVerlof ⟨2024, 3, 30⟩ ⟨2024, 7, 22⟩ (.ander 0)) ⟨2026, 4, 23⟩ = true ∧ v (voorbeeldZiekRondVerlof ⟨2024, 3, 31⟩ ⟨2024, 7, 23⟩ (.ander 0)) ⟨2026, 4, 24⟩ = true := by decide +kernel

/-- **Ziek door de zwangerschap telt vóór het verlof niet mee, ziek door de bevalling na het verlof wel.** Wie aan één stuk ziek is, van vóór tot na het verlof, heeft vanaf de dag na het verlof nog twee jaren. Was het geen zwangerschapsklacht, dan vallen alleen de dagen van het verlof weg, ook als dat is opgedeeld. -/
theorem art7_670_lid1_zwangerschap : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    let verlof : Kraamverlof := { van := Datum.nr ⟨2024, 4, 1⟩, bevallen := some (Datum.nr ⟨2024, 5, 12⟩), totEnMet := some (Datum.nr ⟨2024, 7, 21⟩) }
    let z (o : Ongeschiktheidsoorzaak) (l : List (Dag × Dag)) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, oorzaak := o }], verloven := [{ verlof with later := l }] }
    v (z .zwangerschap []) ⟨2026, 7, 21⟩ = true ∧ v (z .zwangerschap []) ⟨2026, 7, 22⟩ = false ∧ v (z (.ander 0) []) ⟨2026, 4, 22⟩ = true ∧ v (z (.ander 0) []) ⟨2026, 4, 23⟩ = false ∧
    v (z (.ander 0) [(Datum.nr ⟨2024, 9, 1⟩, Datum.nr ⟨2024, 9, 10⟩)]) ⟨2026, 5, 2⟩ = true ∧ v (z (.ander 0) [(Datum.nr ⟨2024, 9, 1⟩, Datum.nr ⟨2024, 9, 10⟩)]) ⟨2026, 5, 3⟩ = false := by decide +kernel

/-- **Ook klachten door de zwangerschap die pas na het verlof beginnen, geven twee jaren bescherming en niet meer.** Beginnen zij voor een volgend verlof, dan horen zij bij de nieuwe zwangerschap en tellen zij niet mee. Zolang het einde van het verlof niet bekend is, is er nog geen tijd erna. -/
theorem art7_670_lid1_zwangerNaVerlof : let verlof : Kraamverlof := { van := Datum.nr ⟨2024, 4, 1⟩, bevallen := some (Datum.nr ⟨2024, 5, 12⟩), totEnMet := some (Datum.nr ⟨2024, 7, 21⟩) }
    let z (l : List Kraamverlof) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2024, 7, 22⟩, oorzaak := .zwangerschap }], verloven := verlof :: l }; let v (l : List Kraamverlof) (op : Datum) := art7_670_lid1_verbod (z l) op.nr none
    v [] ⟨2026, 7, 21⟩ = true ∧ v [] ⟨2026, 7, 22⟩ = false ∧ v [{ van := Datum.nr ⟨2026, 9, 1⟩ }] ⟨2026, 7, 22⟩ = true ∧
    { z [] with perioden := [{ van := Datum.nr ⟨2024, 7, 21⟩, oorzaak := .zwangerschap }] }.zwangerNaVerlof { van := Datum.nr ⟨2024, 7, 21⟩, oorzaak := .zwangerschap } = false ∧
    ({ verloven := [{ van := Datum.nr ⟨2024, 4, 1⟩ }] } : Ziekteverloop).zwangerNaVerlof { van := Datum.nr ⟨2024, 7, 22⟩, oorzaak := .zwangerschap } = false := by decide +kernel

/-- **Zwangerschapsklachten van vier weken breken een oudere ziekte af, want zij tellen zelf niet mee.** Duren zij 27 dagen, dan loopt de oude telling door. -/
theorem art7_670_lid1_geenSchakel : let z (weer : Datum) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some (Datum.nr ⟨2024, 6, 30⟩) }, { van := Datum.nr ⟨2024, 7, 1⟩, totEnMet := some (weer.nr - 1), oorzaak := .zwangerschap }, { van := weer.nr }] }
    ((z ⟨2024, 7, 28⟩).reeks (Datum.nr ⟨2024, 12, 1⟩)).length = 2 ∧ ((z ⟨2024, 7, 29⟩).reeks (Datum.nr ⟨2024, 12, 1⟩)).length = 1 ∧
    geteldeZiektedagen ((z ⟨2024, 7, 28⟩).reeks (Datum.nr ⟨2024, 7, 20⟩)) 0 (Datum.nr ⟨2024, 7, 20⟩) = 182 ∧ art7_670_lid1_verbod (z ⟨2024, 7, 28⟩) (Datum.nr ⟨2024, 7, 20⟩) none = true := by decide +kernel

/-- **De eerste en de laatste dag van het verlof horen bij het verlof.** Van een ziekte van dag 5 tot en met 25 blijven bij verlof van dag 10 tot en met 20 de dagen 5 tot en met 9 en 21 tot en met 25 over. Is het einde van het verlof nog niet bekend, dan loopt het door. -/
theorem Ziektestuk.knip_grenzen : let k (v t : Dag) := (Ziektestuk.knip [(10, 20)] ⟨v, t, .ander 0, true⟩).map fun s => (s.van, s.tot, s.telt)
    k 5 25 = [(5, 9, true), (10, 20, false), (21, 25, true)] ∧ k 5 10 = [(5, 9, true), (10, 10, false)] ∧ k 20 25 = [(20, 20, false), (21, 25, true)] ∧ k 10 20 = [(10, 20, false)] ∧ k 15 25 = [(15, 20, false), (21, 25, true)] ∧
    k 5 9 = [(5, 9, true)] ∧ k 21 25 = [(21, 25, true)] ∧ ({ van := 10 } : Kraamverlof).tijdvakken 15 = [(10, 15)] := by decide

/-- **Wie niet ziek is, heeft geen ziekteverloop om op te bouwen**: de termijn is dan niet verstreken en er begon ook niets na een verzoek. Op de eerste ziektedag begint de reeks. -/
theorem Ziekteverloop.nietZiek (op : Dag) (v : Option Dag) : ({} : Ziekteverloop).termijnVerstreken op = false ∧ ({} : Ziekteverloop).begonnenNa op v = false ∧
    ((voorbeeldZiek ⟨2026, 1, 1⟩).reeks (Datum.nr ⟨2026, 1, 1⟩)).length = 1 := ⟨rfl, rfl, by decide +kernel⟩

/-- **Het verlof begint bij `van` en het bevallingsverlof op de dag na de bevalling.** Zolang er geen kind is, is er geen bevallingsverlof, en zolang het einde onbekend is, loopt het verlof door. Na opdeling is er ook tijdens het latere deel verlof. -/
theorem Kraamverlof.dagen : let v : Kraamverlof := { van := 10, bevallen := some 20, totEnMet := some 30, later := [(40, 45)] }
    [9, 10, 20, 21, 30, 31, 39, 40, 45, 46].map v.geniet = [false, true, true, true, true, false, false, true, true, false] ∧
    [10, 20, 21, 30, 31, 40, 45, 46].map v.genietBevallingsverlof = [false, false, true, true, false, true, true, false] ∧
    ({ van := 10 } : Kraamverlof).genietBevallingsverlof 99 = false ∧ ({ van := 10 } : Kraamverlof).geniet 99 = true ∧ { v with later := [] }.geniet 31 = false := by decide

/-! ## Langer dan twee jaren (art. 7:670 lid 11) -/

/-- **Tien dagen te laat met de WIA-aanvraag is tien dagen langer bescherming**, en een straf van het UWV van een jaar komt daar nog bij. Is de aanvraag nog niet gedaan, dan loopt de vertraging op. Een vroege aanvraag verkort niets. -/
theorem art7_670_lid11_verlenging (g w a b : Nat) : let z : Ziekteverlenging := { aanvraagUiterlijk := some 100 }
    { z with aanvraagGedaan := some 110 }.dagen 500 = 10 ∧ { z with aanvraagGedaan := some 110, tekortkomingWia := 364 }.dagen 500 = 374 ∧ z.dagen 150 = 50 ∧ { z with aanvraagGedaan := some 90 }.dagen 500 = 0 ∧
    ({ wachttijdWao := w, gezamenlijkWia := g, tekortkomingWia := a, tekortkomingWao := b } : Ziekteverlenging).dagen 7 = w + g + a + b := by
  simp [Ziekteverlenging.dagen]

/-- **De verlenging schuift de twee jaren op, maar niet de zes weken na de AOW-leeftijd.** Wie in het verlengde deel die leeftijd bereikt, is al langer dan twee jaren beschermd geweest en verliest de bescherming meteen. -/
theorem art7_670_lid11_opzeggen : let z (aow : Option Dag) : Ziekteverloop := { voorbeeldZiek ⟨2024, 1, 1⟩ with verlenging := { tekortkomingWia := 364 }, aow := aow }
    let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    v (z none) ⟨2026, 12, 30⟩ = true ∧ v (z none) ⟨2026, 12, 31⟩ = false ∧ v (z (some (Datum.nr ⟨2026, 3, 1⟩))) ⟨2026, 2, 28⟩ = true ∧ v (z (some (Datum.nr ⟨2026, 3, 1⟩))) ⟨2026, 3, 1⟩ = false ∧
    v (z (some (Datum.nr ⟨2023, 3, 1⟩))) ⟨2024, 2, 11⟩ = true ∧ v (z (some (Datum.nr ⟨2023, 3, 1⟩))) ⟨2024, 2, 12⟩ = false := by decide +kernel

/-! ## Niet meewerken aan herstel (art. 7:670a lid 1) -/

/-- Een zieke werknemer die iets weigert wat de werkgever van hem vraagt. -/
@[artikel "7:670a" 1]
structure Herstelweigering where
  /-- `aowLeeftijd` hoeft niet te worden ingevuld voor het opzegverbod: dat volgt uit `Ziekteverloop.aow`. -/
  geval : Ziektegeval
  vraag : Herstelvraag
  deugdelijkeGrond : Bool := false
  /-- De werkgever heeft hem "schriftelijk … gemaand tot nakoming". -/
  schriftelijkGemaand : Bool := false
  /-- De werkgever heeft "om die reden" de betaling van het loon gestaakt. -/
  loonGestaakt : Bool := false
  /-- Hij gaf daarvan onverwijld kennis, zoals art. 7:629 lid 7 vraagt. -/
  loonstopGemeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:670a lid 1: vervalt het opzegverbod bij ziekte? De werknemer weigert "zonder deugdelijke grond" een plicht uit art. 7:660a, en de werkgever heeft hem schriftelijk gemaand of het loon gestaakt. -/
@[artikel "7:670a" 1]
def art7_670a_lid1_vervalt (w : Herstelweigering) : Bool :=
  art7_660a_verplicht w.geval w.vraag && !w.deugdelijkeGrond && (w.schriftelijkGemaand || (w.loonGestaakt && w.loonstopGemeld))

/-- De weigering, met de AOW-leeftijd zoals die uit het ziekteverloop en dag `op` volgt. -/
@[artikel "7:670a" 1]
def Herstelweigering.opDag (w : Herstelweigering) (z : Ziekteverloop) (op : Dag) : Herstelweigering := { w with geval := { w.geval with aowLeeftijd := z.aow.any (· ≤ op) } }

/-- Art. 7:670 lid 1 met 7:670a lid 1: het opzegverbod bij ziekte, als de werknemer misschien iets weigert. -/
@[artikel "7:670" 1, artikel "7:670a" 1]
def opzegverbodBijZiekte (z : Ziekteverloop) (op : Dag) (verzoekOntvangen : Option Dag) (weigering : Option Herstelweigering) : Bool :=
  art7_670_lid1_verbod z op verzoekOntvangen && !weigering.any fun w => art7_670a_lid1_vervalt (w.opDag z op)

/-- **Wie passend werk weigert, verliest zijn ontslagbescherming pas na een schriftelijke waarschuwing of een gemelde loonstop.** Met een goede reden mag hij weigeren, en een plicht die hij niet heeft, kan hij niet schenden. -/
theorem art7_670a_lid1_gevallen : let w : Herstelweigering := { geval := { ziekVoorEigenWerk := true }, vraag := .arbeid true false true }
    let v (w : Herstelweigering) := opzegverbodBijZiekte (voorbeeldZiek ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 6, 1⟩) none (some w)
    opzegverbodBijZiekte (voorbeeldZiek ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 6, 1⟩) none none = true ∧ v w = true ∧ v { w with schriftelijkGemaand := true } = false ∧ v { w with loonGestaakt := true } = false ∧ v { w with loonGestaakt := true, loonstopGemeld := false } = true ∧
    v { w with schriftelijkGemaand := true, deugdelijkeGrond := true } = true ∧ v { w with schriftelijkGemaand := true, vraag := .arbeid false false true } = true ∧
    v { w with schriftelijkGemaand := true, vraag := .planVanAanpak .evalueren } = false := by decide +kernel

/-- **Na de AOW-leeftijd hoeft hij niet aan een plan van aanpak mee te werken, en kost weigeren hem dus geen bescherming.** Beslissend is of hij die leeftijd op de dag van opzegging heeft; wat bij de weigering is ingevuld, doet er niet toe. -/
theorem art7_670a_lid1_aow (ingevuld : Bool) : let w : Herstelweigering := { geval := { ziekVoorEigenWerk := true, aowLeeftijd := ingevuld }, vraag := .planVanAanpak .evalueren, schriftelijkGemaand := true }; let op := Datum.nr ⟨2026, 6, 1⟩
    let v (aow : Option Dag) := opzegverbodBijZiekte { voorbeeldZiek ⟨2026, 5, 1⟩ with aow := aow } op none (some w)
    v none = false ∧ v (some op) = true ∧ v (some (op + 1)) = false := by cases ingevuld <;> decide +kernel

/-- **Naar de letter beloont de wet de weigeraar.** Lid 1 zet "artikel 670, lid 1, onderdeel a" buiten toepassing. Dat onderdeel is de uitzondering die het verbod na twee jaren laat eindigen. Zonder die uitzondering blijft van lid 1 over: niet opzeggen zolang hij ziek is, tenzij hij ziek werd na de aanvraag. Dan zou iemand die al drie jaar ziek is en weigert mee te werken, beschermd zijn, en iemand die wel meewerkt niet. Bedoeld is dat het verbod zelf vervalt. -/
@[verkeerdeVerwijzing in "7:670a" lid 1, staat "7:670" lid 1 onder "a", bedoeld "7:670" lid 1]
theorem art7_670a_lid1_verkeerdOnderdeel : let z := voorbeeldZiek ⟨2023, 6, 1⟩; let op := Datum.nr ⟨2026, 6, 1⟩
    let w : Herstelweigering := { geval := { ziekVoorEigenWerk := true }, vraag := .arbeid true false true, schriftelijkGemaand := true }
    let zonderOnderdeelA := (z.aanvang op).isSome && !z.begonnenNa op none
    art7_670a_lid1_vervalt w = true ∧ zonderOnderdeelA = true ∧ opzegverbodBijZiekte z op none none = false ∧ opzegverbodBijZiekte z op none (some w) = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
