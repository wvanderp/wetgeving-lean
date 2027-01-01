import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurBedrijfsruimte

/-!
# Samenhang: renovatie met of zonder de huurder (art. 7:220, 7:228, 7:232, 7:274 en 7:296)

Art. 7:220 lid 2 laat de verhuurder renoveren terwijl de huur doorloopt. Volgens lid 4 mag hij ook opzeggen omdat hij de zaak dringend nodig heeft voor renovatie, "voor zover zulks kan worden gebracht onder de wettelijke opzeggingsgronden" voor zo'n zaak. Welke gronden dat zijn, hangt af van wat er is verhuurd.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 7:301: valt de huur op dag `d` nog buiten art. 7:291–7:300? Bij een overeenkomst van twee jaar of korter, totdat zij wordt omgezet (lid 2) of partijen een andere overeenkomst sluiten (lid 3). Daarna gelden die artikelen wel, ook bij een afwijkende overeenkomst waarvoor op tijd goedkeuring is gevraagd; wat de rechter daarin goedkeurt, staat hier niet. Leeskeuze: lid 3 gaat ervan uit dat de nieuwe overeenkomst onder art. 7:292 lid 1 valt of daarvan afwijkt, en dus niet meer kort is; bij een afwijkende telt zij hier vanaf de dag waarop goedkeuring is gevraagd. Andere lezing: lid 3 houdt alleen de omzetting van lid 2 tegen, en de oude korte huur blijft kort tot zij eindigt. -/
@[artikel "7:301" 1, artikel "7:301" 2, artikel "7:301" 3]
def KorteBedrijfshuur.nogKort (k : KorteBedrijfshuur) (d : Dag) : Bool := k.vrij && !k.nieuwGewoon && !k.nieuwAfwijkend.any (· ≤ d) && (k.omgezet d).isNone

/-- **Zodra voor een afwijkende nieuwe overeenkomst goedkeuring is gevraagd, telt de korte winkelhuur niet meer als kort** (art. 7:301 lid 3, gekozen lezing): op de dag van het verzoek al niet, de dag ervoor nog wel. Zonder nieuwe overeenkomst blijft zij kort tot twee jaar om zijn. -/
theorem art7_301_lid3_dagVanVerzoek : let d := Datum.nr ⟨2027, 6, 1⟩; let kort : KorteBedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 24 }; let nieuw := { kort with nieuwAfwijkend := some d }
    nieuw.nogKort (d - 1) = true ∧ nieuw.nogKort d = false ∧ kort.nogKort d = true ∧ kort.nogKort (Datum.nr ⟨2027, 12, 31⟩) = true ∧ kort.nogKort (Datum.nr ⟨2028, 1, 1⟩) = false := by decide +kernel

/-- Een opzegging omdat de verhuurder wil renoveren (art. 7:220 lid 4). -/
@[artikel "7:220" 4]
structure Renovatieopzegging where
  /-- Wat er is verhuurd, en of de gronden van art. 7:274 daarvoor al gelden (art. 7:232). -/
  huur : Woonhuur
  /-- De renovatie is ook mogelijk zonder de huur te beëindigen. -/
  kanMetHuurder : Bool := false
  dringendNodig : Bool := true
  /-- Bij woonruimte: de huurder kan andere passende woonruimte krijgen. -/
  passendeWoonruimte : Bool := true
  /-- Bij woonruimte: het contract van de huurder, als het voor een doelgroep is (art. 7:274c–7:274f). -/
  contract : Option Doelgroepcontract := none
  /-- De opzegging zelf, voor de gewone regels van art. 7:228 lid 2. -/
  opzegging : Huuropzegging
  /-- Het voorstel om met voortzetting van de huur te renoveren (lid 2), als de verhuurder dat deed. -/
  voorstel : Option Renovatievoorstel := none
  /-- De verhuurder volgde een vorige op: de band tussen die twee, en de dag van de schriftelijke kennisgeving aan de huurder (art. 7:274 lid 5 onder b en 7:296 lid 2). -/
  opvolging : Option (Bedrijfsgebruiker × Option Dag) := none
  /-- Waar art. 7:228 geldt: voor bepaalde of onbepaalde tijd. Bij een korte winkelhuur: na de afgesproken tijd, als de huurder met goedvinden bleef (art. 7:230). -/
  duur : Huurduur := .onbepaald
  /-- Bij bedrijfsruimte: tegen het einde van welke termijn. -/
  moment : Bedrijfshuur.Moment := .eersteTermijn
  /-- Bij bedrijfsruimte na de eerste termijn (art. 7:296 lid 3): het belang van de verhuurder weegt zwaarder; ontruiming is niet van de huurder te vergen. -/
  belangVerhuurderZwaarder : Bool := false
  nietTeVergen : Bool := false
  /-- Bij bedrijfsruimte: een overeenkomst van twee jaar of korter (art. 7:301). -/
  korteHuur : Option KorteBedrijfshuur := none
  deriving DecidableEq, Repr

/-- Art. 7:220 lid 4: kan de verhuurder de huur op deze grond beëindigen? Bij woonruimte volgens art. 7:274 lid 1 onder c en lid 3, bij bedrijfsruimte volgens art. 7:296 lid 1 onder b, en na de eerste termijn ook na een redelijke afweging van de belangen (lid 3). Kocht de verhuurder het pand, dan moet hij bij beide drie jaar wachten met een beroep op dringend gebruik (art. 7:274 lid 5 onder b en 7:296 lid 2); voor de afweging van lid 3 geldt die wachttijd niet. Voor een ander gebouw noemt de wet geen gronden; daar telt alleen art. 7:228 lid 2.
Is die huur voor bepaalde tijd, dan loopt zij vanzelf af (lid 1) en kan de verhuurder niet eerder opzeggen; een beding dat dat wel toestaat, staat hier niet. Dat geldt ook voor een vakantiehuis (art. 7:232 lid 2) en voor een winkel die voor twee jaar of korter is verhuurd, zolang art. 7:301 haar buiten art. 7:296 houdt (`KorteBedrijfshuur.nogKort`): is de afgesproken tijd om en liep de huur voor onbepaalde tijd door (art. 7:230), dan kan de verhuurder haar zonder grond opzeggen.
Een jongere, student of promovendus hoeft geen andere passende woonruimte te kunnen krijgen (art. 7:274 lid 1 onder c, `Eigengebruik.passendeWoonruimteNodig`).
Voor een kamer bij een hospita geldt art. 7:274 de eerste negen maanden niet (art. 7:232 lid 3). De hospita houdt zich wel aan de vorm en de termijn van art. 7:271 (`Woonopzegging`); die staan hier niet, ook niet dat zij bij bepaalde tijd pas tegen het einde daarvan kan opzeggen (lid 1).
Een redelijk voorstel maakt geen verschil: lid 2 en 3 "doen niet af aan" deze bevoegdheid. -/
@[artikel "7:220" 4, artikel "7:228" 1, artikel "7:232" 2, artikel "7:232" 3, artikel "7:274" 1, artikel "7:301" 1, artikel "7:301" 3]
def Renovatieopzegging.mogelijk (r : Renovatieopzegging) : Bool :=
  let z := r.opzegging
  let volgens228 := r.duur == .onbepaald && z.gewoonGeldig r.huur.object
  if r.huur.geldt .opzeggingsgronden z.op then (Huurgrond.eigenGebruik { gebruik := .renovatie r.kanMetHuurder, dringendNodig := r.dringendNodig, passendeWoonruimte := r.passendeWoonruimte, opvolging := r.opvolging.map (·.2), contract := r.contract }).toewijsbaar r.huur.object z.op z.tegen z.tegen
  else if r.huur.object.bedrijfsruimte then
    match r.korteHuur.filter (·.nogKort z.op) with
    | some k => decide (naMaandenVanaf k.ingang k.afgesproken ≤ z.op) && volgens228
    | none => [Bedrijfsgrond.dringendGebruik .zelf (.renovatie r.kanMetHuurder) r.dringendNodig r.opvolging, .belangenafweging r.belangVerhuurderZwaarder r.nietTeVergen].any fun g => g.ruimte r.moment z.op != .moetAfwijzen
  else r.huur.afdeling5 || volgens228

/-- **Moet de woning tot op het casco worden gestript, dan kan de verhuurder opzeggen; kan de huurder blijven zitten, dan niet**, en moet hij het met een redelijk voorstel doen. Deed hij zo'n voorstel, dan kan hij nog steeds opzeggen (lid 4), al moet de huurder het werk dan ook toelaten. Voor een winkel geldt tegen het einde van de eerste termijn hetzelfde. Een kantoorhuur voor onbepaalde tijd kan hij ook opzeggen als
de huurder had kunnen blijven, mits tegen een betaaldag en op tijd (art. 7:228 lid 2); een kantoorhuur voor bepaalde tijd loopt vanzelf af (lid 1). -/
theorem art7_220_lid4_opzeggen (o t i : Dag) (b : List Dag) (v : Option Renovatievoorstel) : let z : Huuropzegging := ⟨o, t, b⟩; let huis : Renovatieopzegging := { huur := { object := voorbeeldHuis, ingegaan := i }, opzegging := z, voorstel := v }; let winkel := { huis with huur := { object := .zaak voorbeeldWoning .kleinhandel true, ingegaan := i } }; let kantoor := { huis with huur := { object := voorbeeldKantoor, ingegaan := i } }
    huis.mogelijk = true ∧ { huis with kanMetHuurder := true }.mogelijk = false ∧ { huis with dringendNodig := false }.mogelijk = false ∧ { huis with passendeWoonruimte := false }.mogelijk = false ∧
    winkel.mogelijk = true ∧ { winkel with kanMetHuurder := true }.mogelijk = false ∧ { winkel with dringendNodig := false }.mogelijk = false ∧
    { kantoor with kanMetHuurder := true }.mogelijk = z.gewoonGeldig voorbeeldKantoor ∧ ({ redelijk := true } : Renovatievoorstel).gedogen = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- **Wie een verhuurd huis of een winkel koopt, kan zich de eerste drie jaar niet beroepen op een dringende renovatie**, ook niet als die alleen zonder de huurder kan (art. 7:274 lid 5 onder b en 7:296 lid 2). Bij een winkel helpt na de eerste termijn nog wel een redelijke afweging van de belangen (lid 3): daarvoor geldt de wachttijd niet. Gemeld op 1 januari 2026: een opzegging van 1 juni 2026 helpt niet, een van 2 januari 2029 wel. Wie een winkel van zijn ouders kreeg, hoeft niet te wachten; bij een woning wel. -/
theorem art7_220_lid4_koper : let k := Datum.nr ⟨2026, 1, 1⟩; let juni := Datum.nr ⟨2026, 6, 1⟩; let vrij := Datum.nr ⟨2029, 1, 2⟩
    let r (v : Verhuurobject) (band : Bedrijfsgebruiker) (op : Dag) : Renovatieopzegging := { huur := { object := v, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }, opzegging := ⟨op, op + 400, []⟩, opvolging := some (band, some k) }; let winkel : Verhuurobject := .zaak voorbeeldWoning .kleinhandel true
    (r voorbeeldHuis .ander juni).mogelijk = false ∧ (r winkel .ander juni).mogelijk = false ∧ (r voorbeeldHuis .ander (vrij - 1)).mogelijk = false ∧ (r winkel .ander (vrij - 1)).mogelijk = false ∧ (r voorbeeldHuis .ander vrij).mogelijk = true ∧ (r winkel .ander vrij).mogelijk = true ∧
    (r winkel (.verwant ⟨0, 1⟩) juni).mogelijk = true ∧ (r voorbeeldHuis (.verwant ⟨0, 1⟩) juni).mogelijk = false ∧ { r winkel .ander juni with moment := .tweedeTermijn, belangVerhuurderZwaarder := true }.mogelijk = true := by decide +kernel

/-- **Na de eerste termijn kan een winkelier ook weg moeten voor een renovatie waarbij hij had kunnen blijven**, als het belang van de verhuurder zwaarder weegt en vertrek van hem te vergen is (art. 7:296 lid 3). Is de winkel voor twee jaar of korter verhuurd, dan kan tussentijds opzeggen niet; duurt het gebruik langer, dan gelden de gewone regels (art. 7:301). -/
theorem art7_220_lid4_winkel : let i := Datum.nr ⟨2026, 1, 1⟩; let op := Datum.nr ⟨2027, 6, 1⟩; let kort : KorteBedrijfshuur := { ingang := i, afgesproken := 24 }
    let winkel : Renovatieopzegging := { huur := { object := .zaak voorbeeldWoning .kleinhandel true, ingegaan := i }, opzegging := ⟨op, op + 400, []⟩ }; let later := { winkel with kanMetHuurder := true, moment := .tweedeTermijn, belangVerhuurderZwaarder := true }
    later.mogelijk = true ∧ { later with moment := .eersteTermijn }.mogelijk = false ∧ { later with belangVerhuurderZwaarder := false }.mogelijk = false ∧ { later with nietTeVergen := true }.mogelijk = false ∧
    { winkel with korteHuur := some kort }.mogelijk = false ∧ { winkel with korteHuur := some { kort with afgesproken := 25 } }.mogelijk = true ∧ { winkel with korteHuur := some { kort with nieuwGewoon := true } }.mogelijk = true ∧
    { winkel with korteHuur := some kort, opzegging := ⟨Datum.nr ⟨2028, 1, 1⟩, Datum.nr ⟨2031, 1, 1⟩, []⟩ }.mogelijk = true := by decide +kernel

/-- **Loopt een winkelhuur van een jaar stilzwijgend door, dan kan de verhuurder haar in het tweede jaar gewoon opzeggen** (art. 7:228 lid 2, 7:230 en 7:301 lid 1); na twee jaar heeft de winkelier de volle bescherming (lid 2). Vroegen partijen in december 2027 goedkeuring voor een afwijkende overeenkomst, dan gelden in 2030 de gronden van art. 7:296 (lid 3), ook al is de huur niet omgezet. -/
theorem art7_220_lid4_korteWinkel : let i := Datum.nr ⟨2026, 1, 1⟩; let jaar : KorteBedrijfshuur := { ingang := i, afgesproken := 12 }; let proef : KorteBedrijfshuur := { ingang := i, afgesproken := 24, nieuwAfwijkend := some (Datum.nr ⟨2027, 12, 1⟩) }
    let r (k : KorteBedrijfshuur) (kan : Bool) (op : Datum) : Renovatieopzegging := { huur := { object := .zaak voorbeeldWoning .kleinhandel true, ingegaan := i }, kanMetHuurder := kan, opzegging := ⟨op.nr, op.nr + 400, []⟩, korteHuur := some k }
    (r jaar true ⟨2027, 6, 1⟩).mogelijk = true ∧ (r jaar true ⟨2027, 1, 1⟩).mogelijk = true ∧ (r jaar true ⟨2026, 12, 31⟩).mogelijk = false ∧ { r jaar true ⟨2027, 6, 1⟩ with duur := .bepaald (i + 700) }.mogelijk = false ∧ (r jaar true ⟨2028, 1, 1⟩).mogelijk = false ∧ (r jaar false ⟨2028, 1, 1⟩).mogelijk = true ∧
    proef.omgezet (Datum.nr ⟨2030, 1, 1⟩) = none ∧ (r proef false ⟨2030, 1, 1⟩).mogelijk = true ∧ (r proef true ⟨2030, 1, 1⟩).mogelijk = false ∧ (r proef false ⟨2027, 6, 1⟩).mogelijk = false := by decide +kernel

/-- **Moet een studentenhuis tot op het casco worden gestript, dan moet de student eruit, ook als hij niets anders kan vinden**; een groot gezin en een gewone huurder niet (art. 7:274 lid 1 onder c). -/
theorem art7_220_lid4_student (o t i : Dag) (b : List Dag) : let c : Doelgroepcontract := { groep := .student, daarnaNaar := some .student, ingegaan := i }; let r (c : Option Doelgroepcontract) : Renovatieopzegging := { huur := { object := voorbeeldHuis, ingegaan := i }, passendeWoonruimte := false, contract := c, opzegging := ⟨o, t, b⟩ }
    (r (some c)).mogelijk = true ∧ (r (some { c with groep := .grootGezin, daarnaNaar := some .grootGezin })).mogelijk = false ∧ (r none).mogelijk = false ∧ { r (some c) with kanMetHuurder := true }.mogelijk = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Uit een vakantiehuis dat voor onbepaalde tijd is verhuurd, kan de huurder ook weg als hij tijdens de renovatie had kunnen blijven**, want de opzeggingsgronden voor woningen gelden daar niet (art. 7:232 lid 2). Is het voor een vaste periode verhuurd, dan loopt die gewoon af (art. 7:228 lid 1); dat geldt ook voor een kantoor. Een hospita heeft die vrijheid alleen de eerste negen maanden (lid 3): hier tot en met 14 oktober. Haar huur voor bepaalde tijd loopt niet vanzelf af, dus opzeggen moet zij ook dan (art. 7:271 lid 1). -/
theorem art7_220_lid4_vakantiehuis (o t i e : Dag) (b : List Dag) : let tijdens (h : Woonhuur) (op : Dag) : Renovatieopzegging := { huur := h, kanMetHuurder := true, opzegging := ⟨op, t, b⟩ }; let kamer : Woonhuur := { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 15⟩, bijVerhuurderInHuis := true }; let okt := Datum.nr ⟨2026, 10, 14⟩
    (tijdens { object := voorbeeldHuis, ingegaan := i, naarAardKort := true } o).mogelijk = true ∧ { tijdens { object := voorbeeldHuis, ingegaan := i, naarAardKort := true } o with duur := .bepaald e }.mogelijk = false ∧ { tijdens { object := voorbeeldKantoor, ingegaan := i } o with duur := .bepaald e }.mogelijk = false ∧ (tijdens { object := voorbeeldHuis, ingegaan := i } o).mogelijk = false ∧
    (tijdens kamer okt).mogelijk = true ∧ { tijdens kamer okt with duur := .bepaald e }.mogelijk = true ∧ (tijdens kamer (okt + 1)).mogelijk = false ∧ (tijdens { kamer with eerderGehuurd := true } okt).mogelijk = false := by
  have h : Woonhuur.geldt { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 15⟩, bijVerhuurderInHuis := true } .opzeggingsgronden (Datum.nr ⟨2026, 10, 14⟩) = false := by decide +kernel
  have h' : Woonhuur.geldt { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 15⟩, bijVerhuurderInHuis := true } .opzeggingsgronden (Datum.nr ⟨2026, 10, 14⟩ + 1) = true := by decide +kernel
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · simp only [Renovatieopzegging.mogelijk, h]; rfl
  · simp only [Renovatieopzegging.mogelijk, h]; rfl
  · simp only [Renovatieopzegging.mogelijk, h']; rfl

end Wetgeving.BurgerlijkWetboek
