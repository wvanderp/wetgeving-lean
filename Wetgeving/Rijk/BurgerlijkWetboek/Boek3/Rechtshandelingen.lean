import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen

/-!
# Burgerlijk Wetboek Boek 3, titel 2: rechtshandelingen, vorm, nietigheid en wilsgebreken (art. 3:32–3:44 en 3:57–3:58)

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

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

/-- Art. 3:33 en 3:35: geen wil betekent geen rechtshandeling, tenzij de ander de verklaring of gedraging redelijkerwijs als zodanig mocht opvatten. Dan kan niemand zich tegenover hem op het ontbreken van de wil beroepen. -/
@[artikel "3:33", artikel "3:35"]
def art3_35_gebonden (wil verklaard wederpartijMochtVertrouwen : Bool) : Bool := verklaard && (wil || wederpartijMochtVertrouwen)

/-- Art. 3:35 vult de wil aan, niet de verklaring; het vertrouwen moet wel op een verklaring of gedraging steunen. -/
theorem art3_35_zonderGedraging (w v : Bool) : art3_35_gebonden w false v = false := rfl

/-- **Zelfs een verklaring onder een stoornis blijft staan tegenover wie er redelijk op vertrouwde.** Art. 3:35 maakt geen uitzondering voor art. 3:34. -/
theorem art3_35_bijStoornis (s : Stoornis) : art3_35_gebonden (!s.wilOntbreekt) true true = true := by simp [art3_35_gebonden]

/-- Art. 3:36: bescherming van een derde, geen wederpartij. Hij moet redelijkerwijs een rechtsbetrekking hebben aangenomen (of haar einde) én in redelijk vertrouwen daarop hebben gehandeld. -/
@[artikel "3:36"]
def art3_36_derdeBeschermd (mochtAannemen heeftOpVertrouwenGehandeld : Bool) : Bool := mochtAannemen && heeftOpVertrouwenGehandeld

/-- **Een derde moet meer laten zien dan een wederpartij**: alleen vertrouwen volstaat voor art. 3:35, niet voor art. 3:36. -/
theorem art3_36_strenger : art3_35_gebonden false true true = true ∧ art3_36_derdeBeschermd true false = false := by decide

/-- Hoe een verklaring is gedaan. -/
@[artikel "3:37" 1, artikel "3:37" 2]
inductive Verklaringsvorm where
  | mondeling
  /-- Besloten in een gedraging. -/
  | gedraging
  | schriftelijk
  /-- Bij exploit van een deurwaarder. -/
  | exploit
  deriving DecidableEq, Repr

/-- Art. 3:37 lid 1 en 2: elke vorm is goed, tenzij iets anders is bepaald. Is schriftelijk voorgeschreven, dan mag het ook bij exploit, tenzij de strekking zich verzet. -/
@[artikel "3:37" 1, artikel "3:37" 2]
def Verklaringsvorm.voldoet (v : Verklaringsvorm) (schriftelijkVereist : Bool) (strekkingSluitExploitUit : Bool := false) : Bool :=
  !schriftelijkVereist || v == .schriftelijk || (v == .exploit && !strekkingSluitExploitUit)

/-- Wat er met een gerichte verklaring onderweg gebeurt (art. 3:37 lid 3 en 5). -/
@[artikel "3:37" 3, artikel "3:37" 5]
structure Bezorging where
  /-- De dag waarop zij de geadresseerde bereikte. -/
  bereikt : Option Dag
  /-- De dag waarop zij hem zonder zijn toedoen zou hebben bereikt. -/
  zouBereikt : Dag
  /-- Niet of te laat bereikt door hemzelf, door personen voor wie hij aansprakelijk is of door omstandigheden die hem betreffen en voor zijn risico zijn. -/
  risicoGeadresseerde : Bool := false
  /-- De dag waarop een intrekking hem bereikte. -/
  intrekkingBereikt : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:37 lid 3: de dag waarop de verklaring werkt. Lid 5: een intrekking werkt alleen als zij hem eerder of gelijktijdig bereikt. Leeskeuze: ligt de vertraging bij de ontvanger, dan werkt zij op de dag waarop zij hem anders had bereikt;
de tekst zegt alleen dat zij werking heeft. -/
@[artikel "3:37" 3, artikel "3:37" 5]
def Bezorging.werktOp (b : Bezorging) : Option Dag :=
  let dag := if b.risicoGeadresseerde then some (b.bereikt.elim b.zouBereikt (min b.zouBereikt)) else b.bereikt
  dag.bind fun d => if b.intrekkingBereikt.any (· ≤ d) then none else some d

/-- **Een opzegging versturen is niet genoeg**: raakt de brief zoek zonder dat het aan de ontvanger ligt, dan is er niet opgezegd. Laat hij de brief liggen of was hij onbereikbaar op een manier die voor zijn risico is, dan wel. -/
theorem art3_37_zoek (d : Dag) : Bezorging.werktOp ⟨none, d, false, none⟩ = none ∧ Bezorging.werktOp ⟨none, d, true, none⟩ = some d := ⟨rfl, rfl⟩

/-- Art. 3:37 lid 4: een fout van de bode of het middel van de afzender komt voor de afzender, tenzij de ontvanger de wijze van overbrengen bepaalde. -/
@[artikel "3:37" 4]
def art3_37_lid4_geldt {α : Type} (bedoeld ontvangen : α) (ontvangerBepaaldeWijze : Bool) : Option α := if ontvangerBepaaldeWijze then some bedoeld else some ontvangen

/-! ## Voorwaarde en tijdsbepaling (art. 3:38) -/

/-- Een voorwaarde of tijdsbepaling (art. 3:38 lid 1). -/
@[artikel "3:38" 1]
inductive Voorwaarde where
  /-- De gevolgen beginnen bij de vervulling. -/
  | opschortend
  /-- De gevolgen eindigen bij de vervulling. -/
  | ontbindend
  deriving DecidableEq, Repr

/-- Art. 3:38: werkt de handeling op dag `op`? De vervulling werkt niet terug (lid 2). -/
@[artikel "3:38" 1, artikel "3:38" 2]
def Voorwaarde.werkt (v : Voorwaarde) (vervuld : Option Dag) (op : Dag) : Bool := match v with
  | .opschortend => vervuld.any (· ≤ op)
  | .ontbindend => !vervuld.any (· ≤ op)

/-- **Tot de dag van vervulling verandert er niets**, ook niet achteraf. Een vernietiging doet dat wel (art. 3:53). -/
theorem art3_38_geenTerugwerking (v : Voorwaarde) (d op : Dag) (h : op < d) : v.werkt (some d) op = v.werkt none op := by
  have : ¬ d ≤ op := Nat.not_le.2 h
  cases v <;> simp [Voorwaarde.werkt, this]

/-! ## Gedeeltelijk nietig, omzetten en verboden verkrijgers (art. 3:41–3:43) -/

/-- Art. 3:41: bij een gebrek in een deel blijft de rest staan, tenzij die er onverbrekelijk mee samenhangt. -/
@[artikel "3:41"]
def art3_41_restGeldig (onverbrekelijkVerband : Bool) : Bool := !onverbrekelijkVerband

/-- Art. 3:42: een nietige handeling werkt als een andere geldige handeling als haar strekking daar genoeg op lijkt en die zou zijn verricht, tenzij dat onredelijk is tegenover een belanghebbende die geen partij was. -/
@[artikel "3:42"]
def art3_42_converteert (g : Geldigheid) (strekkingBeantwoordt andereGeldig zouZijnVerricht onredelijkVoorDerde : Bool) : Bool :=
  g == .nietig && strekkingBeantwoordt && andereGeldig && zouZijnVerricht && !onredelijkVoorDerde

/-- Wie goederen in een bepaalde positie niet mag verkrijgen (art. 3:43 lid 1). -/
@[artikel "3:43" 1]
inductive VerbodenVerkrijging where
  /-- a: rechters, officieren, griffiers, advocaten, deurwaarders en notarissen, bij een geding in hun eigen rechtsgebied. `erfgenaam`: lid 2, krachtens testament van of verkrijging uit de nalatenschap door wettelijke erfgenamen. -/
  | betwistGoed (inEigenRechtsgebied erfgenaam : Bool)
  /-- b: ambtenaren die het goed zelf verkopen of ten overstaan van wie het wordt verkocht. -/
  | doorHemVerkocht
  /-- c: personen met openbaar gezag, van overheidsgoederen in hun beheer. Lid 3: niet bij goedkeuring of openbare verkoop. -/
  | overheidsgoedInBeheer (goedgekeurd openbareVerkoop : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:43: is de handeling nietig? Dan is ook schadevergoeding verschuldigd. Rechtstreeks of via een tussenpersoon maakt niet uit. -/
@[artikel "3:43" 1, artikel "3:43" 2, artikel "3:43" 3]
def VerbodenVerkrijging.nietig : VerbodenVerkrijging → Bool
  | .betwistGoed gebied erfgenaam => gebied && !erfgenaam
  | .doorHemVerkocht => true
  | .overheidsgoedInBeheer goedgekeurd openbaar => !(goedgekeurd || openbaar)

/-- **Op een openbare veiling mag de wethouder gemeentegrond kopen, de ambtenaar die de veiling houdt niet.** Lid 3 geldt alleen voor onderdeel c. -/
theorem art3_43_veiling : (VerbodenVerkrijging.overheidsgoedInBeheer false true).nietig = false ∧ VerbodenVerkrijging.doorHemVerkocht.nietig = true := by decide

/-- Art. 3:43 lid 3: wie de goedkeuring geeft. -/
@[artikel "3:43" 3]
inductive Goedkeurder where
  | kroon
  | gedeputeerdeStaten
  | commissarisVanDeKoning
  deriving DecidableEq, Repr

/-- De hoedanigheid van de verkrijger uit art. 3:43 lid 3. -/
@[artikel "3:43" 3]
inductive Verkrijgershoedanigheid where
  | raadslidOfWethouder
  | burgemeester
  | ander
  deriving DecidableEq, Repr

@[artikel "3:43" 3]
def Verkrijgershoedanigheid.goedkeurder : Verkrijgershoedanigheid → Goedkeurder
  | .raadslidOfWethouder => .gedeputeerdeStaten
  | .burgemeester => .commissarisVanDeKoning
  | .ander => .kroon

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

/-- Welk gebrek van de rechtshandeling dit is. -/
def Wilsgebrekfeit.gebrek : Wilsgebrekfeit → Gebrek
  | .bedreiging .. => .bedreiging
  | .bedrogMededeling .. | .bedrogVerzwijging .. | .bedrogKunstgreep => .bedrog
  | .misbruik .. => .misbruikVanOmstandigheden

/-- Art. 3:44 lid 1 en 5: kan het slachtoffer tegenover deze wederpartij vernietigen? Kwam het gebrek van een derde, dan niet als de wederpartij geen reden had het te vermoeden. -/
@[artikel "3:44" 1, artikel "3:44" 5]
def art3_44_vernietigbaar (w : Wilsgebrekfeit) (bewogenTotHandeling vanDerde wederpartijHadRedenTeVermoeden : Bool) : Bool :=
  w.aanwezig && bewogenTotHandeling && (!vanDerde || wederpartijHadRedenTeVermoeden)

/-- **"De beste auto van Nederland" is geen bedrog, ook niet als de verkoper beter weet.** -/
theorem art3_44_aanprijzing (o : Bool) : (Wilsgebrekfeit.bedrogMededeling o true).aanwezig = false := by cases o <;> rfl

/-- **Wie door een buitenstaander is bedreigd, zit vast aan een wederpartij die van niets wist.** -/
theorem art3_44_derde (w : Wilsgebrekfeit) (b : Bool) : art3_44_vernietigbaar w b true false = false := by simp [art3_44_vernietigbaar]

/-! ## Toestemming en bekrachtiging (art. 3:57 en 3:58) -/

/-- Art. 3:57: is voor een handeling toestemming van een overheid of een ander nodig, dan kan elke onmiddellijk belanghebbende een redelijke termijn aanzeggen. Komt de toestemming niet op tijd, dan heeft de handeling tegenover hem geen gevolg. -/
@[artikel "3:57"]
def art3_57_blijftZonderGevolg (toestemmingVereist : Bool) (termijnTot : Option Dag) (verkregenOp : Option Dag) (op : Dag) : Bool :=
  toestemmingVereist && termijnTot.any fun t => decide (t < op) && !verkregenOp.any (· ≤ t)

/-- Art. 3:58 lid 1 en 2: een later vervuld vereiste bekrachtigt de handeling als alle onmiddellijk belanghebbenden haar intussen als geldig behandelden. Dat geldt niet als zij nietig is door onbekwaamheid en de persoon later bekwaam wordt. -/
@[artikel "3:58" 1, artikel "3:58" 2]
def art3_58_bekrachtigd (vereisteLaterVervuld allenAlsGeldigAangemerkt nietigDoorOnbekwaamheid : Bool) : Bool :=
  vereisteLaterVervuld && allenAlsGeldigAangemerkt && !nietigDoorOnbekwaamheid

/-- **Het testament van een vijftienjarige wordt niet geldig doordat hij ouder wordt.** -/
theorem art3_58_testament (a b : Bool) : art3_58_bekrachtigd a b true = false := by simp [art3_58_bekrachtigd]

/-- Art. 3:58 lid 3: rechten die derden intussen kregen, houden de bekrachtiging niet tegen, maar worden geëerbiedigd. -/
@[artikel "3:58" 3]
def art3_58_lid3_derdeHoudtRecht (verkregenVoorBekrachtiging : Bool) : Bool := verkregenVoorBekrachtiging

end Wetgeving.BurgerlijkWetboek
