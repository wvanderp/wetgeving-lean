import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen

/-!
# Burgerlijk Wetboek Boek 3, titel 2: rechtshandelingen, vorm, nietigheid en wilsgebreken (art. 3:32–3:44 en 3:57–3:58)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Een `Rechtshandeling` heeft nul of meer gebreken (`Gebrek`), elk met een gevolg: nietig, vernietigbaar of geen. Het zwaarste gevolg telt (`Rechtshandeling.geldigheid`). Boek 6 en 7 voegen gebreken toe met `Gebrek.anders`; dwaling bij een
overeenkomst (art. 6:228) heeft al een eigen naam. De pauliana (art. 3:45) staat in `Pauliana.lean`, het vernietigen zelf in `Vernietiging.lean`, wie onbekwaam is in `Handelingsbekwaamheid.lean`. Art. 3:59 staat bij `Schakelbepaling`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat een rechtshandeling is -/

/-- Eenzijdig of meerzijdig, en bij eenzijdig: gericht tot bepaalde personen of niet. Dat onderscheid beslist in art. 3:32, 3:34, 3:45 en 3:56. -/
inductive Zijdigheid where
  /-- Zoals een opzegging. -/
  | eenzijdigGericht
  /-- Zoals een testament of het aanvaarden van een erfenis. -/
  | eenzijdigOngericht
  /-- Zoals een overeenkomst. -/
  | meerzijdig
  deriving DecidableEq, Repr

/-- Geldig, vernietigbaar (geldig tot zij wordt vernietigd) of nietig (van het begin af zonder gevolg), van licht naar zwaar. -/
inductive Geldigheid where
  | geldig
  | vernietigbaar
  | nietig
  deriving DecidableEq, Repr

def Geldigheid.zwaarte : Geldigheid → Nat
  | .geldig => 0
  | .vernietigbaar => 1
  | .nietig => 2

/-- Het zwaarste van twee gevolgen. -/
def Geldigheid.zwaarste (a b : Geldigheid) : Geldigheid := if a.zwaarte ≤ b.zwaarte then b else a

/-- Strijd met een dwingende wetsbepaling (art. 3:40 lid 2 en 3). -/
@[artikel "3:40" 2, artikel "3:40" 3]
structure Wetsstrijd where
  /-- Lid 2: de bepaling beschermt uitsluitend één partij bij een meerzijdige rechtshandeling. -/
  beschermtEenPartij : Bool := false
  /-- Lid 3: de bepaling wil de geldigheid van zulke handelingen niet aantasten. -/
  tastGeldigheidNietAan : Bool := false
  /-- Lid 2, slot: uit de strekking volgt een ander gevolg. -/
  andersNaarStrekking : Option Geldigheid := none
  deriving DecidableEq, Repr

/-- De gebreken van een rechtshandeling. -/
@[artikel "3:32" 2, artikel "3:33", artikel "3:34" 2, artikel "3:39", artikel "3:40" 1, artikel "3:40" 2, artikel "3:43" 1, artikel "3:44" 1, artikel "3:45" 1]
inductive Gebrek where
  /-- Art. 3:32 lid 2. -/
  | onbekwaamheid
  /-- Art. 3:33: geen wil gericht op het rechtsgevolg, zonder dat art. 3:35 de wederpartij helpt. -/
  | geenWil
  /-- Art. 3:34: de wil ontbrak door een geestelijke stoornis. -/
  | geestelijkeStoornis
  /-- Art. 3:39; `wetAnders`: het gevolg dat de wet zelf aan het vormgebrek geeft. -/
  | vorm (wetAnders : Option Geldigheid)
  /-- Art. 3:40 lid 1: inhoud of strekking in strijd met de goede zeden of de openbare orde. -/
  | goedeZedenOfOpenbareOrde
  /-- Art. 3:40 lid 2 en 3. -/
  | wetsstrijd (w : Wetsstrijd)
  /-- Art. 3:43: verkrijging door een verboden persoon. -/
  | verbodenVerkrijger
  /-- Art. 3:44 lid 2. -/
  | bedreiging
  /-- Art. 3:44 lid 3. -/
  | bedrog
  /-- Art. 3:44 lid 4. -/
  | misbruikVanOmstandigheden
  /-- Art. 3:45, zie `Pauliana.lean`. -/
  | benadeling
  /-- Art. 6:228: dwaling bij een overeenkomst. -/
  | dwaling
  /-- Een gebrek uit een andere wet of een ander boek. -/
  | anders (gevolg : Geldigheid)
  deriving DecidableEq, Repr

/-- Art. 3:40 lid 2 en 3: het gevolg van strijd met een dwingende wetsbepaling. -/
@[artikel "3:40" 2, artikel "3:40" 3]
def Wetsstrijd.gevolg (w : Wetsstrijd) (z : Zijdigheid) : Geldigheid :=
  if w.tastGeldigheidNietAan then .geldig
  else w.andersNaarStrekking.getD (if w.beschermtEenPartij && z == .meerzijdig then .vernietigbaar else .nietig)

/-- Het gevolg van één gebrek. Onbekwaamheid en stoornis maken een eenzijdige, ongerichte handeling nietig en elke andere vernietigbaar (art. 3:32 lid 2 en 3:34 lid 2). -/
@[artikel "3:32" 2, artikel "3:33", artikel "3:34" 2, artikel "3:39", artikel "3:40" 1, artikel "3:40" 2, artikel "3:40" 3, artikel "3:43" 1, artikel "3:44" 1, artikel "3:45" 1]
def Gebrek.gevolg (z : Zijdigheid) : Gebrek → Geldigheid
  | .onbekwaamheid | .geestelijkeStoornis => if z == .eenzijdigOngericht then .nietig else .vernietigbaar
  | .geenWil | .goedeZedenOfOpenbareOrde | .verbodenVerkrijger => .nietig
  | .vorm w => w.getD .nietig
  | .wetsstrijd w => w.gevolg z
  | .bedreiging | .bedrog | .misbruikVanOmstandigheden | .benadeling | .dwaling => .vernietigbaar
  | .anders g => g

/-- Een rechtshandeling, met wat Boek 3 erover vraagt. -/
@[artikel "3:33"]
structure Rechtshandeling where
  zijdigheid : Zijdigheid
  omNiet : Bool := false
  /-- Betreft een registergoed (art. 3:50 lid 2). -/
  registergoed : Bool := false
  gebreken : List Gebrek := []
  deriving DecidableEq, Repr

/-- Hoe een rechtshandeling ervoor staat: het zwaarste gevolg van haar gebreken. -/
def Rechtshandeling.geldigheid (r : Rechtshandeling) : Geldigheid := r.gebreken.foldr (fun g uit => (g.gevolg r.zijdigheid).zwaarste uit) .geldig

private theorem zwaarste_nietig (a : Geldigheid) : a.zwaarste .nietig = .nietig ∧ Geldigheid.nietig.zwaarste a = .nietig := by cases a <;> decide

/-- **Eén nietigheidsgrond is genoeg**, welke andere gebreken er ook zijn. -/
theorem Rechtshandeling.nietig_door_een (r : Rechtshandeling) (g : Gebrek) (hg : g ∈ r.gebreken) (hn : g.gevolg r.zijdigheid = .nietig) : r.geldigheid = .nietig := by
  unfold geldigheid
  generalize r.gebreken = gs at hg
  induction gs with
  | nil => cases hg
  | cons h t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hg with rfl | ht
    · rw [hn]; exact (zwaarste_nietig _).2
    · rw [ih ht]; exact (zwaarste_nietig _).1

/-- **De koop van een onbekwame geldt tot iemand haar vernietigt, zijn testament geldt nooit.** -/
theorem art3_32_onbekwame : Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := [.onbekwaamheid] } = .vernietigbaar ∧
    Rechtshandeling.geldigheid { zijdigheid := .eenzijdigOngericht, gebreken := [.onbekwaamheid] } = .nietig := by decide

/-- **Dezelfde beschermende bepaling maakt een koop vernietigbaar en een eenzijdige handeling nietig**: art. 3:40 lid 2 maakt de uitzondering alleen voor meerzijdige handelingen. Een opzegging in strijd met zo'n bepaling is dus nietig,
tenzij de strekking iets anders zegt. -/
theorem art3_40_eenzijdig : (Wetsstrijd.mk true false none).gevolg .meerzijdig = .vernietigbaar ∧ (Wetsstrijd.mk true false none).gevolg .eenzijdigGericht = .nietig := by decide

/-- **Welk gebrek wat doet**, bij een overeenkomst, een gerichte en een ongerichte eenzijdige handeling. Alleen onbekwaamheid en stoornis maken een opzegging vernietigbaar en een testament nietig. -/
theorem Gebrek.gevolg_tabel (z : Zijdigheid) (a : Option Geldigheid) :
    [Zijdigheid.meerzijdig, .eenzijdigGericht, .eenzijdigOngericht].map (Gebrek.onbekwaamheid.gevolg ·) = [.vernietigbaar, .vernietigbaar, .nietig] ∧
    [Zijdigheid.meerzijdig, .eenzijdigGericht, .eenzijdigOngericht].map (Gebrek.geestelijkeStoornis.gevolg ·) = [.vernietigbaar, .vernietigbaar, .nietig] ∧
    [Gebrek.geenWil, .goedeZedenOfOpenbareOrde, .verbodenVerkrijger].map (·.gevolg z) = [.nietig, .nietig, .nietig] ∧
    [Gebrek.bedreiging, .bedrog, .misbruikVanOmstandigheden, .benadeling, .dwaling].map (·.gevolg z) = List.replicate 5 .vernietigbaar ∧
    (Gebrek.vorm none).gevolg z = .nietig ∧ (Gebrek.vorm (some .vernietigbaar)).gevolg z = .vernietigbaar ∧ (Gebrek.wetsstrijd ⟨true, true, a⟩).gevolg z = .geldig := by
  cases z <;> exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- **Strijd met een dwingende bepaling maakt nietig**, tenzij zij één partij beschermt, haar strekking iets anders zegt (lid 2) of zij de geldigheid niet wil raken (lid 3). -/
theorem art3_40_uitzonderingen (z : Zijdigheid) (b : Bool) : (Wetsstrijd.gevolg {} z) = .nietig ∧ Wetsstrijd.gevolg { tastGeldigheidNietAan := true } z = .geldig ∧
    Wetsstrijd.gevolg { beschermtEenPartij := b, andersNaarStrekking := some .geldig } z = .geldig ∧ Wetsstrijd.gevolg { beschermtEenPartij := true } .eenzijdigOngericht = .nietig := by
  cases z <;> cases b <;> decide

/-- Het zwaarste gebrek telt, in welke volgorde zij ook staan. -/
theorem Rechtshandeling.geldigheid_zwaarste (z : Zijdigheid) : Rechtshandeling.geldigheid { zijdigheid := z } = .geldig ∧ Rechtshandeling.geldigheid { zijdigheid := z, gebreken := [.bedrog, .anders .geldig] } = .vernietigbaar ∧
    Rechtshandeling.geldigheid { zijdigheid := z, gebreken := [.anders .geldig, .bedrog] } = .vernietigbaar ∧ Rechtshandeling.geldigheid { zijdigheid := z, gebreken := [.goedeZedenOfOpenbareOrde, .bedrog] } = .nietig := by
  cases z <;> decide

/-! ## Wil en verklaring (art. 3:33–3:37) -/

/-- De geestelijke stoornis bij een verklaring (art. 3:34 lid 1). -/
@[artikel "3:34" 1]
structure Stoornis where
  /-- De stoornis, blijvend of tijdelijk, belette een redelijke waardering van de betrokken belangen. -/
  beletteWaardering : Bool
  /-- Bewezen dat de verklaring onder invloed van de stoornis is gedaan. -/
  onderInvloedBewezen : Bool := false
  nadelig : Bool := false
  /-- Het nadeel was toen redelijkerwijs niet te voorzien. -/
  nadeelOnvoorzienbaar : Bool := false
  /-- De wederpartij weerlegt het vermoeden met bewijs. -/
  vermoedenWeerlegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:34 lid 1: de wil wordt geacht te ontbreken. Was de handeling nadelig, dan wordt de invloed van de stoornis vermoed, tenzij het nadeel niet te voorzien was. -/
@[artikel "3:34" 1]
def Stoornis.wilOntbreekt (s : Stoornis) : Bool :=
  s.beletteWaardering || s.onderInvloedBewezen || (s.nadelig && !s.nadeelOnvoorzienbaar && !s.vermoedenWeerlegd)

/-- **Een nadelige koop tijdens een psychose telt als niet gewild**, tenzij het nadeel niet te voorzien was of de wederpartij het vermoeden weerlegt. Belette de stoornis een redelijke afweging, dan helpt tegenbewijs over de invloed niet. -/
theorem art3_34_vermoeden : Stoornis.wilOntbreekt { beletteWaardering := false } = false ∧ Stoornis.wilOntbreekt { beletteWaardering := false, nadelig := true } = true ∧
    Stoornis.wilOntbreekt { beletteWaardering := false, nadelig := true, nadeelOnvoorzienbaar := true } = false ∧ Stoornis.wilOntbreekt { beletteWaardering := false, nadelig := true, vermoedenWeerlegd := true } = false ∧
    Stoornis.wilOntbreekt { beletteWaardering := true, vermoedenWeerlegd := true } = true ∧ Stoornis.wilOntbreekt { beletteWaardering := false, onderInvloedBewezen := true } = true := by decide

/-- Hoe een ander een verklaring of gedraging opvatte (art. 3:35). -/
@[artikel "3:35"]
structure Opvatting where
  /-- Hij heeft haar werkelijk als een verklaring van deze strekking opgevat. -/
  heeftZoOpgevat : Bool := true
  /-- Die zin mocht hij er in de omstandigheden redelijkerwijs aan toekennen. -/
  mochtZoOpvatten : Bool := true
  /-- Hij vatte haar op als tot hem gericht. -/
  totHemGericht : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:35: tegen hem is geen beroep mogelijk op het ontbreken van de wil. -/
@[artikel "3:35"]
def Opvatting.beschermd (o : Opvatting) : Bool := o.heeftZoOpgevat && o.mochtZoOpvatten && o.totHemGericht

/-- Art. 3:33 en 3:35: zonder wil geen rechtshandeling, tenzij de ander door zijn opvatting van de verklaring of gedraging is beschermd. -/
@[artikel "3:33", artikel "3:35"]
def art3_35_gebonden (wil verklaard : Bool) (ander : Opvatting) : Bool := verklaard && (wil || ander.beschermd)

/-- Art. 3:35 vult de wil aan, niet de verklaring; het vertrouwen moet wel op een verklaring of gedraging steunen. -/
theorem art3_35_zonderGedraging (w : Bool) (o : Opvatting) : art3_35_gebonden w false o = false := rfl

/-- **Wie wist dat het een grap was, kan je er niet aan houden**, ook niet als een ander het serieus had mogen nemen. Ook wie het te snel geloofde of wie een gesprek tussen anderen opving, is niet beschermd. Was de wil er wel, dan doet de opvatting er niet toe. -/
theorem art3_35_grap (o : Opvatting) : art3_35_gebonden false true {} = true ∧ art3_35_gebonden false true { heeftZoOpgevat := false } = false ∧ art3_35_gebonden false true { mochtZoOpvatten := false } = false ∧
    art3_35_gebonden false true { totHemGericht := false } = false ∧ art3_35_gebonden true true o = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:34 lid 2 en 3:35: het gebrek dat een stoornis geeft, om in `Rechtshandeling.gebreken` te zetten. `ander`: de opvatting van wie zich op de handeling beroept; `none` als er niemand is tot wie zij was gericht, zoals bij een testament. -/
@[artikel "3:34" 2, artikel "3:35"]
def Stoornis.gebreken (s : Stoornis) (ander : Option Opvatting) : List Gebrek := if s.wilOntbreekt && !ander.any (·.beschermd) then [.geestelijkeStoornis] else []

/-- **Zelfs een verklaring onder een stoornis blijft staan tegenover wie er redelijk op vertrouwde.** Art. 3:35 maakt geen uitzondering voor art. 3:34. Wie de stoornis had moeten opmerken, houdt een vernietigbare koop over; een testament is nietig. -/
theorem art3_35_bijStoornis (s : Stoornis) (h : s.wilOntbreekt = true) : art3_35_gebonden (!s.wilOntbreekt) true {} = true ∧
    Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := s.gebreken (some {}) } = .geldig ∧
    Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := s.gebreken (some { mochtZoOpvatten := false }) } = .vernietigbaar ∧
    Rechtshandeling.geldigheid { zijdigheid := .eenzijdigOngericht, gebreken := s.gebreken none } = .nietig := by
  simp [art3_35_gebonden, Stoornis.gebreken, h, Opvatting.beschermd]; decide

/-- Een stoornis zonder invloed op de wil geeft geen gebrek. -/
theorem art3_34_geenInvloed (s : Stoornis) (o : Option Opvatting) (h : s.wilOntbreekt = false) : s.gebreken o = [] := by simp [Stoornis.gebreken, h]

/-- Waarop een derde afging (art. 3:36). -/
@[artikel "3:36"]
structure Derdenvertrouwen where
  /-- Op grond van een verklaring of gedraging van wie hij tegenover zich vindt. -/
  opVerklaringOfGedraging : Bool := true
  /-- Hij nam het ontstaan, bestaan of tenietgaan van een bepaalde rechtsbetrekking werkelijk aan. -/
  heeftAangenomen : Bool := true
  /-- Dat mocht hij redelijkerwijs uit de verklaring of gedraging opmaken. -/
  mochtAannemen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:36: voor welke handelingen van de derde geen beroep op de onjuistheid mogelijk is. Bij elke handeling staat of hij haar "in redelijk vertrouwen op de juistheid van die veronderstelling" deed; de bescherming geldt alleen "met betrekking tot deze handeling". -/
@[artikel "3:36"]
def Derdenvertrouwen.beschermd (d : Derdenvertrouwen) (handelingen : List (String × Bool)) : List String :=
  if d.opVerklaringOfGedraging && d.heeftAangenomen && d.mochtAannemen then (handelingen.filter (·.2)).map (·.1) else []

/-- **Een derde moet meer laten zien dan een wederpartij**: alleen vertrouwen volstaat voor art. 3:35, niet voor art. 3:36. En wie na de waarheid nog eens handelt, is alleen voor de eerste handeling beschermd. -/
theorem art3_36_strenger (h : List (String × Bool)) : art3_35_gebonden false true {} = true ∧ Derdenvertrouwen.beschermd {} [] = [] ∧ Derdenvertrouwen.beschermd {} [("koop", true), ("tweede koop", false)] = ["koop"] ∧
    Derdenvertrouwen.beschermd { opVerklaringOfGedraging := false } h = [] ∧ Derdenvertrouwen.beschermd { heeftAangenomen := false } h = [] ∧ Derdenvertrouwen.beschermd { mochtAannemen := false } h = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Hoe een verklaring is gedaan. -/
@[artikel "3:37" 1, artikel "3:37" 2]
inductive Verklaringsvorm where
  | mondeling
  /-- Besloten in een gedraging. -/
  | gedraging
  /-- In een onderhands geschrift. -/
  | schriftelijk
  /-- Bij exploit van een deurwaarder. -/
  | exploit
  /-- Bij akte van een notaris, dus ook schriftelijk. -/
  | notarieleAkte
  deriving DecidableEq, Repr

/-- Art. 3:37 lid 1 en 2: elke vorm is goed, tenzij iets anders is bepaald. Is schriftelijk voorgeschreven, dan mag het ook bij exploit, tenzij de strekking zich verzet. Voor een andere voorgeschreven vorm: `voldoetAan`. -/
@[artikel "3:37" 1, artikel "3:37" 2]
def Verklaringsvorm.voldoet (v : Verklaringsvorm) (schriftelijkVereist : Bool) (strekkingSluitExploitUit : Bool := false) : Bool :=
  !schriftelijkVereist || v == .schriftelijk || v == .notarieleAkte || (v == .exploit && !strekkingSluitExploitUit)

/-- Wat over de vorm is bepaald (art. 3:37 lid 1, "Tenzij anders is bepaald"). -/
@[artikel "3:37" 1, artikel "3:37" 2]
inductive Vormeis where
  | geen
  | schriftelijk (strekkingSluitExploitUit : Bool)
  /-- Alleen deze vorm, zoals een notariële akte. -/
  | alleen (v : Verklaringsvorm)
  deriving DecidableEq, Repr

/-- Art. 3:37 lid 1 en 2: voldoet de verklaring aan wat is bepaald? -/
@[artikel "3:37" 1, artikel "3:37" 2]
def Verklaringsvorm.voldoetAan (v : Verklaringsvorm) : Vormeis → Bool
  | .geen => v.voldoet false
  | .schriftelijk sluitUit => v.voldoet true sluitUit
  | .alleen w => v == w

/-- **Is een notariële akte voorgeschreven, dan is een brief niet genoeg, en een exploit ook niet**: lid 2 gaat alleen over "schriftelijk". Is niets bepaald, dan kan het ook met een knik. -/
theorem art3_37_vormen (v : Verklaringsvorm) : let alle : List Verklaringsvorm := [.mondeling, .gedraging, .schriftelijk, .exploit, .notarieleAkte]
    v.voldoetAan .geen = true ∧ alle.map (·.voldoetAan (.schriftelijk false)) = [false, false, true, true, true] ∧ alle.map (·.voldoetAan (.schriftelijk true)) = [false, false, true, false, true] ∧
    alle.map (·.voldoetAan (.alleen .notarieleAkte)) = [false, false, false, false, true] ∧ v.voldoet true = v.voldoetAan (.schriftelijk false) := by cases v <;> decide

/-- Een intrekking die de geadresseerde bereikte (art. 3:37 lid 5). -/
@[artikel "3:37" 5]
structure Intrekking where
  op : Dag
  /-- Kwam zij op dezelfde dag als de verklaring, dan pas daarna. -/
  laterDieDag : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:37 lid 5: "eerder dan of gelijktijdig met de ingetrokken verklaring". -/
@[artikel "3:37" 5]
def Intrekking.opTijd (i : Intrekking) (verklaringBereikt : Dag) : Bool := decide (i.op < verklaringBereikt) || (i.op == verklaringBereikt && !i.laterDieDag)

/-- Wat er met een gerichte verklaring onderweg gebeurt (art. 3:37 lid 3 en 5). -/
@[artikel "3:37" 3, artikel "3:37" 5]
structure Bezorging where
  /-- De dag waarop zij de geadresseerde bereikte. -/
  bereikt : Option Dag
  /-- De dag waarop zij hem zonder zijn toedoen zou hebben bereikt. -/
  zouBereikt : Dag
  /-- Niet of te laat bereikt door hemzelf, door personen voor wie hij aansprakelijk is of door omstandigheden die hem betreffen en voor zijn risico zijn. -/
  risicoGeadresseerde : Bool := false
  /-- Een intrekking die hem bereikte. -/
  intrekkingBereikt : Option Intrekking := none
  deriving DecidableEq, Repr

/-- Art. 3:37 lid 3: de dag waarop de verklaring werkt. Leeskeuze: ligt de vertraging bij de ontvanger, dan werkt zij op de dag waarop zij hem anders had bereikt; de tekst zegt alleen dat zij werking heeft. Lid 5: een intrekking werkt alleen als zij hem
niet later bereikt dan de verklaring zelf, ook als die door zijn toedoen later kwam. Leeskeuze: kwam de verklaring door zijn toedoen nooit aan, dan telt de dag waarop zij hem had bereikt. Andere lezing: dan is elke intrekking op tijd. -/
@[artikel "3:37" 3, artikel "3:37" 5]
def Bezorging.werktOp (b : Bezorging) : Option Dag :=
  if b.intrekkingBereikt.any (·.opTijd (b.bereikt.getD b.zouBereikt)) then none
  else if b.risicoGeadresseerde then some (b.bereikt.elim b.zouBereikt (min b.zouBereikt)) else b.bereikt

/-- **Een opzegging versturen is niet genoeg**: raakt de brief zoek zonder dat het aan de ontvanger ligt, dan is er niet opgezegd. Laat hij de brief liggen of was hij onbereikbaar op een manier die voor zijn risico is, dan wel. -/
theorem art3_37_zoek (d : Dag) : Bezorging.werktOp ⟨none, d, false, none⟩ = none ∧ Bezorging.werktOp ⟨none, d, true, none⟩ = some d := ⟨rfl, rfl⟩

/-- **Een brief die te laat komt, werkt vanaf de dag van aankomst**, maar lag dat aan de ontvanger, dan vanaf de dag waarop zij er had moeten zijn. Kwam zij juist eerder, dan telt die dag. -/
theorem art3_37_teLaat : Bezorging.werktOp { bereikt := some 10, zouBereikt := 5 } = some 10 ∧ Bezorging.werktOp ⟨some 10, 5, true, none⟩ = some 5 ∧ Bezorging.werktOp ⟨some 3, 5, true, none⟩ = some 3 := by decide

/-- **'s Ochtends opzeggen en 's middags intrekken is te laat**; tegelijk of een dag eerder mag wel. Kwam de brief door de ontvanger pas op dag 10 aan, dan is een intrekking op dag 7 nog op tijd; kwam zij door hem nooit aan, dan telt dag 5. -/
theorem art3_37_intrekking (r : Bool) : (Bezorging.werktOp ⟨some 5, 5, r, some ⟨5, true⟩⟩ = some 5) ∧ Bezorging.werktOp ⟨some 5, 5, r, some { op := 5 }⟩ = none ∧ Bezorging.werktOp ⟨some 5, 5, r, some ⟨4, true⟩⟩ = none ∧
    Bezorging.werktOp ⟨some 5, 5, r, some { op := 6 }⟩ = some 5 ∧ Bezorging.werktOp ⟨some 10, 5, true, some { op := 7 }⟩ = none ∧ Bezorging.werktOp ⟨some 10, 5, true, some { op := 11 }⟩ = some 5 ∧
    Bezorging.werktOp ⟨none, 5, true, some { op := 5 }⟩ = none ∧ Bezorging.werktOp ⟨none, 5, true, some { op := 6 }⟩ = some 5 := by cases r <;> decide

/-- Art. 3:37 lid 4: een onjuist overgebrachte verklaring geldt zoals de ontvanger haar vernam, als de afzender de bode of het middel daartoe had aangewezen en de ontvanger de wijze van overbrengen niet bepaalde. `none`: dit lid zegt niets, en
of en waarmee de afzender is gebonden volgt uit art. 3:33 en 3:35. -/
@[artikel "3:37" 4]
def art3_37_lid4_geldt {α : Type} (ontvangen : α) (doorAfzenderAangewezen ontvangerBepaaldeWijze : Bool) : Option α := if doorAfzenderAangewezen && !ontvangerBepaaldeWijze then some ontvangen else none

/-- **Voor je eigen bode sta je in, voor een buurman die zich ermee bemoeit niet**, en ook niet als de ontvanger zelf deze weg koos. -/
theorem art3_37_bode {α : Type} (x : α) (b : Bool) : art3_37_lid4_geldt x true false = some x ∧ art3_37_lid4_geldt x false b = none ∧ art3_37_lid4_geldt x true true = none := ⟨rfl, rfl, rfl⟩

/-! ## Voorwaarde en tijdsbepaling (art. 3:38) -/

/-- Een voorwaarde of tijdsbepaling (art. 3:38 lid 1). -/
@[artikel "3:38" 1]
inductive Voorwaarde where
  /-- De gevolgen beginnen bij de vervulling. -/
  | opschortend
  /-- De gevolgen eindigen bij de vervulling. -/
  | ontbindend
  deriving DecidableEq, Repr

/-- Art. 3:38 lid 1: mag de handeling zo worden verricht? Een voorwaarde of tijdsbepaling kan, tenzij uit de wet of uit de aard van de rechtshandeling anders voortvloeit. -/
@[artikel "3:38" 1]
def art3_38_toegestaan (voorwaardeOfTijdsbepaling wetAnders aardAnders : Bool) : Bool := !voorwaardeOfTijdsbepaling || !(wetAnders || aardAnders)

/-- **Een koop onder voorbehoud van financiering kan**, tenzij de wet of de aard van de handeling dat uitsluit; zonder voorwaarde speelt de vraag niet. Art. 4:190 lid 3 is zo'n wet (`Keuzeverklaring.geldig`). -/
theorem art3_38_voorbehoud (w a : Bool) : art3_38_toegestaan true false false = true ∧ art3_38_toegestaan true true a = false ∧ art3_38_toegestaan true w true = false ∧ art3_38_toegestaan false w a = true := by
  cases w <;> cases a <;> decide

/-- Art. 3:38: werkt de handeling op dag `op`? De vervulling werkt niet terug (lid 2). -/
@[artikel "3:38" 1, artikel "3:38" 2]
def Voorwaarde.werkt (v : Voorwaarde) (vervuld : Option Dag) (op : Dag) : Bool := match v with
  | .opschortend => vervuld.any (· ≤ op)
  | .ontbindend => !vervuld.any (· ≤ op)

/-- **Tot de dag van vervulling verandert er niets**, ook niet achteraf. Een vernietiging doet dat wel (art. 3:53). -/
theorem art3_38_geenTerugwerking (v : Voorwaarde) (d op : Dag) (h : op < d) : v.werkt (some d) op = v.werkt none op := by
  have : ¬ d ≤ op := Nat.not_le.2 h
  cases v <;> simp [Voorwaarde.werkt, this]

/-- Vanaf de dag van de vervulling begint of eindigt de werking. -/
theorem art3_38_vanafVervulling (d : Dag) : Voorwaarde.opschortend.werkt (some d) d = true ∧ Voorwaarde.ontbindend.werkt (some d) d = false ∧ Voorwaarde.opschortend.werkt none d = false ∧ Voorwaarde.ontbindend.werkt none d = true := by
  simp [Voorwaarde.werkt]

/-! ## Gedeeltelijk nietig, omzetten en verboden verkrijgers (art. 3:41–3:43) -/

/-- Een deel van een rechtshandeling, zoals een beding (art. 3:41). -/
@[artikel "3:41"]
structure Handelingsdeel where
  gebreken : List Gebrek := []
  /-- Dit deel staat, gelet op inhoud en strekking van de handeling, in onverbrekelijk verband met het nietige deel. -/
  onverbrekelijkVerband : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:41: hoe elk deel ervoor staat. Is een deel nietig, dan blijft de rest in stand "voor zover" die er niet onverbrekelijk mee samenhangt. -/
@[artikel "3:41"]
def art3_41_perDeel (z : Zijdigheid) (delen : List Handelingsdeel) : List Geldigheid :=
  let eigen (d : Handelingsdeel) : Geldigheid := Rechtshandeling.geldigheid { zijdigheid := z, gebreken := d.gebreken }
  delen.map fun d => if delen.any (eigen · == .nietig) && d.onverbrekelijkVerband then .nietig else eigen d

/-- **Eén verboden beding maakt de koop niet nietig.** Alleen wat er onverbrekelijk mee samenhangt, valt mee weg; een deel dat zelf vernietigbaar is, blijft dat. Zolang een deel alleen vernietigbaar is, doet het verband niets. -/
theorem art3_41_beding (z : Zijdigheid) : let verboden : Handelingsdeel := { gebreken := [.goedeZedenOfOpenbareOrde] }
    art3_41_perDeel z [verboden, {}, { onverbrekelijkVerband := true }, { gebreken := [.bedrog] }] = [.nietig, .geldig, .nietig, .vernietigbaar] ∧
    art3_41_perDeel z [{ gebreken := [.bedrog] }, { onverbrekelijkVerband := true }] = [.vernietigbaar, .geldig] := by cases z <;> decide

/-- Art. 3:42: een nietige handeling werkt als een andere geldige handeling als haar strekking daar genoeg op lijkt en die zou zijn verricht, tenzij dat onredelijk is tegenover een belanghebbende die geen partij was. -/
@[artikel "3:42"]
def art3_42_converteert (g : Geldigheid) (strekkingBeantwoordt andereGeldig zouZijnVerricht onredelijkVoorDerde : Bool) : Bool :=
  g == .nietig && strekkingBeantwoordt && andereGeldig && zouZijnVerricht && !onredelijkVoorDerde

/-- **Omzetten vraagt alles tegelijk**: de handeling is nietig (vernietigbaar is niet genoeg), de andere lijkt er genoeg op, is geldig en zou zijn verricht, en geen buitenstaander wordt onredelijk geraakt. -/
theorem art3_42_alleEisen (g : Geldigheid) (s a z o : Bool) : art3_42_converteert g s a z o = true ↔ g = .nietig ∧ s = true ∧ a = true ∧ z = true ∧ o = false := by
  cases g <;> cases s <;> cases a <;> cases z <;> cases o <;> decide

/-- Art. 3:43 lid 1 onder a: de beroepen die geen betwist goed mogen verkrijgen. -/
@[artikel "3:43" 1]
inductive Gerechtsberoep where
  | rechter
  | lidOpenbaarMinisterie
  | gerechtsauditeur
  | griffier
  | advocaat
  | deurwaarder
  | notaris
  deriving DecidableEq, Repr

/-- Art. 3:43 lid 3: wie de goedkeuring geeft. -/
@[artikel "3:43" 3]
inductive Goedkeurder where
  | kroon
  | gedeputeerdeStaten
  | commissarisVanDeKoning
  deriving DecidableEq, Repr

/-- Personen met openbaar gezag (art. 3:43 lid 1 onder c), zoals lid 3 hen indeelt. -/
@[artikel "3:43" 1, artikel "3:43" 3]
inductive DragerOpenbaarGezag where
  | raadslidOfWethouder
  | burgemeester
  | ander
  deriving DecidableEq, Repr

@[artikel "3:43" 3]
def DragerOpenbaarGezag.goedkeurder : DragerOpenbaarGezag → Goedkeurder
  | .raadslidOfWethouder => .gedeputeerdeStaten
  | .burgemeester => .commissarisVanDeKoning
  | .ander => .kroon

/-- Een rechtshandeling die strekt tot verkrijging, "hetzij rechtstreeks, hetzij door tussenkomende personen": de hoedanigheden zijn die van wie het goed uiteindelijk krijgt (art. 3:43). Iemand kan er meer dan één hebben. -/
@[artikel "3:43" 1, artikel "3:43" 2, artikel "3:43" 3]
structure Verkrijgingshandeling where
  gerechtsberoep : Option Gerechtsberoep := none
  /-- a: over het goed is een geding aanhangig voor het gerecht in wiens rechtsgebied hij zijn bediening uitoefent. -/
  gedingInRechtsgebied : Bool := false
  /-- Lid 2: een uiterste wil ten voordele van een wettelijke erfgenaam, of een handeling waardoor die goederen van de nalatenschap verkrijgt. -/
  alsWettelijkErfgenaam : Bool := false
  ambtenaar : Bool := false
  /-- b: hij verkoopt het goed zelf, of het wordt te zijnen overstaan verkocht. -/
  doorOfTenOverstaanVanHem : Bool := false
  gezagsdrager : Option DragerOpenbaarGezag := none
  /-- c: het goed is van het Rijk, een provincie, een gemeente of een andere openbare instelling en aan zijn beheer toevertrouwd. -/
  overheidsgoedInBeheer : Bool := false
  goedgekeurdDoor : Option Goedkeurder := none
  /-- Lid 3: een verkoop in het openbaar. -/
  openbareVerkoop : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:43: is de handeling nietig? Lid 2 geldt alleen voor onderdeel a, lid 3 alleen voor c, en daar telt alleen de goedkeuring van de juiste instantie. -/
@[artikel "3:43" 1, artikel "3:43" 2, artikel "3:43" 3]
def Verkrijgingshandeling.nietig (v : Verkrijgingshandeling) : Bool :=
  (v.gerechtsberoep.isSome && v.gedingInRechtsgebied && !v.alsWettelijkErfgenaam) || (v.ambtenaar && v.doorOfTenOverstaanVanHem) ||
    v.gezagsdrager.any fun g => v.overheidsgoedInBeheer && !v.openbareVerkoop && v.goedgekeurdDoor != some g.goedkeurder

/-- Art. 3:43 lid 1: het gebrek, om in `Rechtshandeling.gebreken` te zetten. -/
@[artikel "3:43" 1]
def Verkrijgingshandeling.gebreken (v : Verkrijgingshandeling) : List Gebrek := if v.nietig then [.verbodenVerkrijger] else []

/-- Wie bij een verkrijging is betrokken (art. 3:43 lid 1). -/
@[artikel "3:43" 1]
inductive Verkrijgingsrol where
  | verkrijger
  | tussenpersoon
  | vervreemder
  deriving DecidableEq, Repr

/-- Art. 3:43 lid 1, slot: zulke handelingen "verplichten de verkrijgers tot schadevergoeding". -/
@[artikel "3:43" 1]
def Verkrijgingshandeling.schadeplichtig (v : Verkrijgingshandeling) (r : Verkrijgingsrol) : Bool := v.nietig && r == .verkrijger

/-- **Op een openbare veiling mag de wethouder gemeentegrond kopen, de ambtenaar die de veiling houdt niet.** Lid 3 geldt alleen voor onderdeel c. -/
theorem art3_43_veiling : Verkrijgingshandeling.nietig { gezagsdrager := some .raadslidOfWethouder, overheidsgoedInBeheer := true, openbareVerkoop := true } = false ∧
    Verkrijgingshandeling.nietig { ambtenaar := true, doorOfTenOverstaanVanHem := true, openbareVerkoop := true } = true := by decide

/-- **Een wethouder die onderhands gemeentegrond koopt, heeft gedeputeerde staten nodig; goedkeuring van de Kroon helpt niet.** Voor de burgemeester is het de commissaris van de Koning, voor anderen de Kroon. -/
theorem art3_43_goedkeuring (g : DragerOpenbaarGezag) (k : Goedkeurder) : let v : Verkrijgingshandeling := { gezagsdrager := some g, overheidsgoedInBeheer := true }
    v.nietig = true ∧ ({ v with goedgekeurdDoor := some k }.nietig = false ↔ k = g.goedkeurder) ∧ { v with overheidsgoedInBeheer := false }.nietig = false ∧
    [DragerOpenbaarGezag.raadslidOfWethouder, .burgemeester, .ander].map (·.goedkeurder) = [.gedeputeerdeStaten, .commissarisVanDeKoning, .kroon] := by cases g <;> cases k <;> decide

/-- **Een advocaat mag het huis waarover in zijn rechtsgebied wordt geprocedeerd niet kopen, een willekeurige koper wel.** Buiten zijn rechtsgebied mag hij het ook kopen. Is hij wettelijk erfgenaam, dan mag hij het bij testament of uit de nalatenschap krijgen (lid 2); van een levende eigenaar kopen mag ook dan niet. -/
theorem art3_43_betwist (b : Gerechtsberoep) : let v : Verkrijgingshandeling := { gerechtsberoep := some b, gedingInRechtsgebied := true }
    v.nietig = true ∧ { v with gerechtsberoep := none }.nietig = false ∧ { v with gedingInRechtsgebied := false }.nietig = false ∧ { v with alsWettelijkErfgenaam := true }.nietig = false := by cases b <;> decide

/-- **De verboden koop is nietig en alleen de koper betaalt de schade.** Een ambtenaar die iets koopt waar hij niets mee te maken heeft, koopt gewoon geldig; erfgenaam zijn (lid 2) helpt niet bij onderdeel b. -/
theorem art3_43_schade (z : Zijdigheid) : let v : Verkrijgingshandeling := { ambtenaar := true, doorOfTenOverstaanVanHem := true, alsWettelijkErfgenaam := true }; let vrij : Verkrijgingshandeling := { ambtenaar := true }
    Rechtshandeling.geldigheid { zijdigheid := z, gebreken := v.gebreken } = .nietig ∧ [Verkrijgingsrol.verkrijger, .tussenpersoon, .vervreemder].map v.schadeplichtig = [true, false, false] ∧
    vrij.gebreken = [] ∧ vrij.schadeplichtig .verkrijger = false ∧ Verkrijgingshandeling.nietig { doorOfTenOverstaanVanHem := true } = false := by cases z <;> decide

/-! ## Bedreiging, bedrog en misbruik van omstandigheden (art. 3:44) -/

/-- Een wilsgebrek met zijn bestanddelen. Telkens moet het de ander tot de handeling hebben bewogen. -/
@[artikel "3:44" 2, artikel "3:44" 3, artikel "3:44" 4]
inductive Wilsgebrekfeit where
  /-- Lid 2: onrechtmatig dreigen met nadeel, zo dat een redelijk oordelend mens erdoor kan worden beïnvloed. -/
  | bedreiging (onrechtmatig redelijkMensBeinvloed : Bool)
  /-- Lid 3: een opzettelijk onjuiste mededeling; `alleenAanprijzing`: in algemene bewoordingen. -/
  | bedrogMededeling (opzettelijk alleenAanprijzing : Bool)
  /-- Lid 3: opzettelijk zwijgen over wat men moest zeggen. -/
  | bedrogVerzwijging (opzettelijk mededelingsplicht : Bool)
  /-- Lid 3: een andere kunstgreep. -/
  | bedrogKunstgreep
  /-- Lid 4: weten of moeten begrijpen dat bijzondere omstandigheden de ander bewegen, en de handeling toch bevorderen terwijl men zich had moeten onthouden. -/
  | misbruik (wistVanOmstandigheden bevorderde hadMoetenWeerhouden : Bool)
  deriving DecidableEq, Repr

@[artikel "3:44" 2, artikel "3:44" 3, artikel "3:44" 4]
def Wilsgebrekfeit.aanwezig : Wilsgebrekfeit → Bool
  | .bedreiging o r => o && r
  | .bedrogMededeling o a => o && !a
  | .bedrogVerzwijging o m => o && m
  | .bedrogKunstgreep => true
  | .misbruik w b h => w && b && h

/-- Art. 3:44 lid 1: welk gebrek van de rechtshandeling dit is; `none` als niet alle bestanddelen er zijn. -/
@[artikel "3:44" 1]
def Wilsgebrekfeit.gebrek (w : Wilsgebrekfeit) : Option Gebrek := if !w.aanwezig then none else match w with
  | .bedreiging .. => some .bedreiging
  | .bedrogMededeling .. | .bedrogVerzwijging .. | .bedrogKunstgreep => some .bedrog
  | .misbruik .. => some .misbruikVanOmstandigheden

/-- Art. 3:44 lid 1 en 5: kan het slachtoffer vernietigen? Kwam het gebrek van iemand die geen partij is, dan niet tegenover een wederpartij die geen reden had het te vermoeden. `wederpartijHadReden`: `none` als er geen wederpartij is, zoals
bij het verwerpen van een erfenis; dan beschermt lid 5 niemand. -/
@[artikel "3:44" 1, artikel "3:44" 5]
def art3_44_vernietigbaar (w : Wilsgebrekfeit) (bewogenTotHandeling vanDerde : Bool) (wederpartijHadReden : Option Bool) : Bool :=
  w.gebrek.isSome && bewogenTotHandeling && (!vanDerde || wederpartijHadReden.getD true)

/-- **"De beste auto van Nederland" is geen bedrog, ook niet als de verkoper beter weet**, en maakt de koop dus niet vernietigbaar. -/
theorem art3_44_aanprijzing (o b d : Bool) (r : Option Bool) : (Wilsgebrekfeit.bedrogMededeling o true).gebrek = none ∧ art3_44_vernietigbaar (.bedrogMededeling o true) b d r = false := by cases o <;> exact ⟨rfl, rfl⟩

/-- **Elk bestanddeel telt**: dreigen met een rechtmatige aangifte, een vergissing, zwijgen zonder plicht om te spreken of een noodtoestand die men niet kon zien, geven geen wilsgebrek. -/
theorem art3_44_bestanddelen (a b c : Bool) : ((Wilsgebrekfeit.bedreiging a b).gebrek = some .bedreiging ↔ a = true ∧ b = true) ∧ ((Wilsgebrekfeit.bedrogMededeling a b).gebrek = some .bedrog ↔ a = true ∧ b = false) ∧
    ((Wilsgebrekfeit.bedrogVerzwijging a b).gebrek = some .bedrog ↔ a = true ∧ b = true) ∧ Wilsgebrekfeit.bedrogKunstgreep.gebrek = some .bedrog ∧
    ((Wilsgebrekfeit.misbruik a b c).gebrek = some .misbruikVanOmstandigheden ↔ a = true ∧ b = true ∧ c = true) := by cases a <;> cases b <;> cases c <;> decide

/-- **Wie door een buitenstaander is bedreigd, zit vast aan een wederpartij die van niets wist.** Had die reden om het te vermoeden, of is er geen wederpartij, zoals bij het verwerpen van een erfenis, dan kan hij wel vernietigen. -/
theorem art3_44_derde (w : Wilsgebrekfeit) (b d : Bool) (r : Option Bool) (h : w.gebrek.isSome = true) : art3_44_vernietigbaar w b true (some false) = false ∧ art3_44_vernietigbaar w true true (some true) = true ∧
    art3_44_vernietigbaar w true true none = true ∧ art3_44_vernietigbaar w true false r = true ∧ art3_44_vernietigbaar w false d r = false := by simp [art3_44_vernietigbaar, h]

/-! ## Toestemming en bekrachtiging (art. 3:57 en 3:58) -/

/-- Wie een vereiste goedkeuring, machtiging, vergunning of andere toestemming geeft (art. 3:57). -/
@[artikel "3:57"]
inductive Toestemmingsgever where
  | overheidsorgaan
  | persoon (isPartij : Bool)
  deriving DecidableEq, Repr

/-- Een aanzegging over een ontbrekende toestemming (art. 3:57). Personen hebben een nummer. -/
@[artikel "3:57"]
structure Toestemmingsaanzegging where
  /-- Van wie toestemming nodig is om het beoogde gevolg te hebben; `none`: van niemand. -/
  toestemmingVan : Option Toestemmingsgever
  aanzegger : Nat
  /-- De aanzegger is onmiddellijk belanghebbende. -/
  onmiddellijkBelanghebbende : Bool := true
  /-- Gericht aan hen die partij bij de rechtshandeling zijn geweest. -/
  aanPartijen : Bool := true
  /-- De laatste dag van de bij de aanzegging gestelde termijn. -/
  termijnTot : Dag
  termijnRedelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:57: kon hij dit aanzeggen? De toestemming moet van een overheidsorgaan komen of van iemand die geen partij is. -/
@[artikel "3:57"]
def Toestemmingsaanzegging.geldig (a : Toestemmingsaanzegging) : Bool :=
  a.toestemmingVan.any (fun t => t != .persoon true) && a.onmiddellijkBelanghebbende && a.aanPartijen && a.termijnRedelijk

/-- Art. 3:57: blijft de handeling op dag `op` ten aanzien van `persoon` zonder gevolg? Alleen "te zijnen aanzien", dus van de aanzegger, en alleen als de toestemming niet binnen de termijn kwam. -/
@[artikel "3:57"]
def Toestemmingsaanzegging.zonderGevolg (a : Toestemmingsaanzegging) (persoon : Nat) (verkregenOp : Option Dag) (op : Dag) : Bool :=
  a.geldig && persoon == a.aanzegger && decide (a.termijnTot < op) && !verkregenOp.any (· ≤ a.termijnTot)

/-- **Wie wacht op een vergunning van een ander, kan een termijn stellen, maar alleen voor zichzelf.** Op de laatste dag kan de vergunning nog komen; daarna is de handeling voor de aanzegger van de baan, ook als zij alsnog komt. -/
theorem art3_57_vergunning : let a : Toestemmingsaanzegging := { toestemmingVan := some .overheidsorgaan, aanzegger := 1, termijnTot := 100 }
    a.zonderGevolg 1 none 101 = true ∧ a.zonderGevolg 1 none 100 = false ∧ a.zonderGevolg 1 (some 100) 101 = false ∧ a.zonderGevolg 1 (some 101) 101 = true ∧ a.zonderGevolg 2 none 101 = false := by decide

/-- **Een dag voor een vergunning die maanden kost, is geen aanzegging.** Ook een buitenstaander, een brief aan de verkeerde of een toestemming die een partij zelf moet geven, telt niet. -/
theorem art3_57_eisen : let a : Toestemmingsaanzegging := { toestemmingVan := some .overheidsorgaan, aanzegger := 1, termijnTot := 100 }
    a.geldig = true ∧ { a with termijnRedelijk := false }.geldig = false ∧ { a with onmiddellijkBelanghebbende := false }.geldig = false ∧ { a with aanPartijen := false }.geldig = false ∧
    { a with toestemmingVan := none }.geldig = false ∧ { a with toestemmingVan := some (.persoon true) }.geldig = false ∧ { a with toestemmingVan := some (.persoon false) }.geldig = true ∧
    { a with termijnRedelijk := false }.zonderGevolg 1 none 101 = false := by decide

/-- Een handeling waaraan een wettelijk vereiste voor de geldigheid ontbrak (art. 3:58). -/
@[artikel "3:58" 1, artikel "3:58" 2]
structure LaterVervuldVereiste where
  verrichtOp : Dag
  /-- De dag waarop het vereiste alsnog is vervuld; op de dag van de handeling zelf: daarna. -/
  vervuldOp : Option Dag
  /-- Alle onmiddellijk belanghebbenden die zich op het gebrek hadden kunnen beroepen, merkten de handeling tussen beide dagen als geldig aan. -/
  allenAlsGeldigAangemerkt : Bool := true
  /-- Lid 2: de handeling is nietig door de onbekwaamheid van wie haar verrichtte. -/
  nietigDoorOnbekwaamheid : Bool := false
  /-- Lid 2: die is daarna bekwaam geworden. -/
  daarnaBekwaam : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:58 lid 1 en 2: de dag waarop de handeling is bekrachtigd; `none`: niet. Lid 2 sluit alleen uit dat zij nietig is door onbekwaamheid en de persoon daarna bekwaam wordt. -/
@[artikel "3:58" 1, artikel "3:58" 2]
def LaterVervuldVereiste.bekrachtigdOp (b : LaterVervuldVereiste) : Option Dag :=
  if b.allenAlsGeldigAangemerkt && !(b.nietigDoorOnbekwaamheid && b.daarnaBekwaam) then b.vervuldOp.filter (b.verrichtOp ≤ ·) else none

/-- **Het testament van een vijftienjarige wordt niet geldig doordat hij ouder wordt.** Is een handeling nietig door onbekwaamheid en wordt het vereiste anders vervuld, zonder dat hij bekwaam wordt, dan kan bekrachtiging wel; ook wie later bekwaam
wordt, kan een ander gebrek nog herstellen. -/
theorem art3_58_testament (v : Dag) (k : Option Dag) (a : Bool) : LaterVervuldVereiste.bekrachtigdOp ⟨v, k, a, true, true⟩ = none ∧ LaterVervuldVereiste.bekrachtigdOp ⟨v, some v, true, true, false⟩ = some v ∧
    LaterVervuldVereiste.bekrachtigdOp ⟨v, some v, true, false, true⟩ = some v := by simp [LaterVervuldVereiste.bekrachtigdOp, Option.filter]

/-- **Bekrachtigen kan alleen als het vereiste later is vervuld en niemand zich intussen op het gebrek beriep.** -/
theorem art3_58_eisen : LaterVervuldVereiste.bekrachtigdOp { verrichtOp := 10, vervuldOp := some 20 } = some 20 ∧ LaterVervuldVereiste.bekrachtigdOp { verrichtOp := 10, vervuldOp := none } = none ∧
    LaterVervuldVereiste.bekrachtigdOp { verrichtOp := 10, vervuldOp := some 9 } = none ∧ LaterVervuldVereiste.bekrachtigdOp { verrichtOp := 10, vervuldOp := some 20, allenAlsGeldigAangemerkt := false } = none := by decide

/-- Art. 3:58 lid 3: moet het recht dat een derde op dag `verkregen` kreeg, bij de bekrachtiging worden geëerbiedigd? Alleen als het "inmiddels", dus na de handeling en voor de bekrachtiging, is verkregen. `opGrensdagErtussen`: viel de verkrijging op de dag van de
handeling of van de bekrachtiging, dan toch na de ene en voor de andere; op andere dagen telt dit niet. Zonder bekrachtiging speelt dit lid niet. -/
@[artikel "3:58" 3]
def LaterVervuldVereiste.eerbiedigtRecht (b : LaterVervuldVereiste) (verkregen : Dag) (opGrensdagErtussen : Bool) : Bool :=
  b.bekrachtigdOp.any fun k => (decide (b.verrichtOp < verkregen) && decide (verkregen < k)) || ((verkregen == b.verrichtOp || verkregen == k) && opGrensdagErtussen)

/-- **Verkocht de eigenaar intussen aan een ander, dan wordt de eerste handeling toch bekrachtigd, maar die ander houdt zijn recht.** Wie al voor de handeling of pas na de bekrachtiging verkreeg, heeft niets aan lid 3. Op die twee dagen zelf beslist
de volgorde: wie 's ochtends kocht terwijl het vereiste 's middags werd vervuld, houdt zijn recht. -/
theorem art3_58_tussendoor (e : Bool) : let b : LaterVervuldVereiste := { verrichtOp := 10, vervuldOp := some 20 }
    b.bekrachtigdOp = some 20 ∧ b.eerbiedigtRecht 11 e = true ∧ b.eerbiedigtRecht 19 e = true ∧ b.eerbiedigtRecht 5 e = false ∧ b.eerbiedigtRecht 9 e = false ∧ b.eerbiedigtRecht 21 e = false ∧
    b.eerbiedigtRecht 10 e = e ∧ b.eerbiedigtRecht 20 e = e ∧ { b with vervuldOp := none }.eerbiedigtRecht 15 e = false := by cases e <;> decide

end Wetgeving.BurgerlijkWetboek
