import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder

/-!
# Binnenvaartpolitiereglement, art. 4.01–4.04 en bijlage 6: geluidsseinen

Bron en keuzes: zie `H01/Begrippen`. De seinen van bijlage 6 staan in de bron als afbeeldingen
(stippen en strepen); de patronen hieronder zijn uit die afbeeldingen overgenomen. Waar de tekst
van het reglement een sein zelf beschrijft (art. 3.30 lid 3, 4.04 lid 1, 6.04a lid 5 en 6, 6.05
lid 5, 6.26 lid 6, 6.28 lid 4, 6.31 lid 3, 6.32 lid 5 en 6.33 lid 1), stemt het patroon daarmee
overeen; dat is bewezen.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Bijlage 6 -/

/-- Bijlage 6: de afdelingen. Afdeling F is "niet overgenomen". -/
inductive Afdeling6 where
  | A | B | C | D | E | G
  deriving DecidableEq, Repr

/-- Bijlage 6: de seinen. -/
inductive Geluidssein where
  -- A. Algemene seinen
  | attentie | ikGaStuurboordUit | ikGaBakboordUit | ikSlaAchteruit | ikKanNietManoeuvreren
  | gevaarVoorAanvaring | medischeHulp | noodsein | blijfWeg | verzoekBrugOfSluis
  -- B.1 Naderen op tegengestelde koersen (algemeen)
  | ikWilStuurboordOpStuurboord | akkoordStuurboordOpStuurboord | neenNietStuurboordOpStuurboord
  -- B.2 Geldersche IJssel en Maas
  | opvarendBakboordOpBakboord | afvarendAkkoordBakboordOpBakboord
  | opvarendStuurboordOpStuurboord | afvarendAkkoordStuurboordOpStuurboord
  -- C. Voorbijlopen
  | ikWilUAanBakboordVoorbijlopen | akkoordAanBakboord | neenUMoetAanStuurboord
  | akkoordIkZalAanStuurboord
  | ikWilUAanStuurboordVoorbijlopen | akkoordAanStuurboord | neenUMoetAanBakboord
  | akkoordIkZalAanBakboord
  | uKuntMijNietVoorbijlopen
  -- D. Keren
  | kerenOverStuurboord | kerenOverBakboord
  -- E. Havens en nevenvaarwateren
  | havenStuurboordUit | havenBakboordUit | havenOversteken
  -- G. Slecht zicht
  | opRadarVarend | opRadarVeerpont | zonderRadarVarend | zonderRadarVeerpont
  | stilliggendGevaarlijk | stilliggendZeegaand
  deriving DecidableEq, Repr

/-- De afdeling van een sein. -/
def Geluidssein.afdeling : Geluidssein → Afdeling6
  | .attentie | .ikGaStuurboordUit | .ikGaBakboordUit | .ikSlaAchteruit | .ikKanNietManoeuvreren
  | .gevaarVoorAanvaring | .medischeHulp | .noodsein | .blijfWeg | .verzoekBrugOfSluis => .A
  | .ikWilStuurboordOpStuurboord | .akkoordStuurboordOpStuurboord
  | .neenNietStuurboordOpStuurboord | .opvarendBakboordOpBakboord
  | .afvarendAkkoordBakboordOpBakboord | .opvarendStuurboordOpStuurboord
  | .afvarendAkkoordStuurboordOpStuurboord => .B
  | .ikWilUAanBakboordVoorbijlopen | .akkoordAanBakboord | .neenUMoetAanStuurboord
  | .akkoordIkZalAanStuurboord | .ikWilUAanStuurboordVoorbijlopen | .akkoordAanStuurboord
  | .neenUMoetAanBakboord | .akkoordIkZalAanBakboord | .uKuntMijNietVoorbijlopen => .C
  | .kerenOverStuurboord | .kerenOverBakboord => .D
  | .havenStuurboordUit | .havenBakboordUit | .havenOversteken => .E
  | .opRadarVarend | .opRadarVeerpont | .zonderRadarVarend | .zonderRadarVeerpont
  | .stilliggendGevaarlijk | .stilliggendZeegaand => .G

/-- Bijlage 6: het patroon van stoten. Een reeks zeer korte stoten is hier zes stoten (het
minimum van art. 1.01 onder C.8). Het noodsein is een reeks klokslagen (art. 4.01 lid 4 noemt
ook herhaalde lange stoten). -/
def Geluidssein.patroon : Geluidssein → List Stoot
  | .attentie => [.lang]
  | .ikGaStuurboordUit => [.kort]
  | .ikGaBakboordUit => [.kort, .kort]
  | .ikSlaAchteruit => [.kort, .kort, .kort]
  | .ikKanNietManoeuvreren => [.kort, .kort, .kort, .kort]
  | .gevaarVoorAanvaring => art1_01_C8_reeksZeerKort 6
  | .medischeHulp => art3_30_lid3_medischeHulp
  | .noodsein => [.klokslagen]
  | .blijfWeg => [.kort, .lang]
  | .verzoekBrugOfSluis => [.lang, .kort, .lang]
  | .ikWilStuurboordOpStuurboord => [.kort, .kort]
  | .akkoordStuurboordOpStuurboord => [.kort, .kort]
  | .neenNietStuurboordOpStuurboord => art1_01_C8_reeksZeerKort 6
  | .opvarendBakboordOpBakboord => [.kort]
  | .afvarendAkkoordBakboordOpBakboord => [.kort]
  | .opvarendStuurboordOpStuurboord => [.kort, .kort]
  | .afvarendAkkoordStuurboordOpStuurboord => [.kort, .kort]
  | .ikWilUAanBakboordVoorbijlopen => [.lang, .lang, .kort, .kort]
  | .akkoordAanBakboord => [.kort, .kort]
  | .neenUMoetAanStuurboord => [.kort]
  | .akkoordIkZalAanStuurboord => [.kort]
  | .ikWilUAanStuurboordVoorbijlopen => [.lang, .lang, .kort]
  | .akkoordAanStuurboord => [.kort]
  | .neenUMoetAanBakboord => [.kort, .kort]
  | .akkoordIkZalAanBakboord => [.kort, .kort]
  | .uKuntMijNietVoorbijlopen => art1_01_C8_reeksZeerKort 6
  | .kerenOverStuurboord => [.lang, .kort]
  | .kerenOverBakboord => [.lang, .kort, .kort]
  | .havenStuurboordUit => [.lang, .lang, .lang, .kort]
  | .havenBakboordUit => [.lang, .lang, .lang, .kort, .kort]
  | .havenOversteken => [.lang, .lang, .lang]
  | .opRadarVarend => [.lang]
  | .opRadarVeerpont => [.lang, .kort, .kort, .kort, .kort]
  | .zonderRadarVarend => [.lang]
  | .zonderRadarVeerpont => [.lang, .kort, .kort, .kort, .kort]
  | .stilliggendGevaarlijk => [.klokslagen]
  | .stilliggendZeegaand => [.kort, .lang, .kort]

/-- De patronen kloppen met de tekst van het reglement: art. 4.04 lid 1 (blijf weg: een korte en
een lange), 6.04a lid 5 en 6 (twee korte; reeks zeer korte), 6.05 lid 5 (een of twee korte),
6.26 lid 6 en 6.28 lid 4 (lang, kort, lang), 6.31 lid 3 (kort, lang, kort), 6.32 lid 5 (een lange;
veerpont een lange en vier korte) en 6.33 lid 1 (een lange). -/
theorem bijlage6_tekst :
    Geluidssein.blijfWeg.patroon = [.kort, .lang] ∧
    Geluidssein.ikWilStuurboordOpStuurboord.patroon = [.kort, .kort] ∧
    Geluidssein.opvarendBakboordOpBakboord.patroon = [.kort] ∧
    Geluidssein.verzoekBrugOfSluis.patroon = [.lang, .kort, .lang] ∧
    Geluidssein.stilliggendZeegaand.patroon = [.kort, .lang, .kort] ∧
    Geluidssein.opRadarVeerpont.patroon = [.lang, .kort, .kort, .kort, .kort] ∧
    Geluidssein.zonderRadarVarend.patroon = [.lang] := by decide

/-- Bevinding: bijlage 6 verwijst bij "Verzoek om medische hulp" naar "3.46, lid 3" (het artikel
bestaat niet; bedoeld is art. 3.30 lid 3), bij het verzoek om bediening van een brug naar "6.26,
lid 7" (vervallen door vernummering; bedoeld is lid 6), en bij de varende veerpont zonder radar
naar "6.33, lid 4" (art. 6.33 heeft drie leden en geen veerpontsein). -/
def bijlage6_verwijzing : Geluidssein → List String
  | .medischeHulp => ["3.46 lid 3"]
  | .verzoekBrugOfSluis => ["6.26 lid 7", "6.28 lid 4"]
  | .zonderRadarVeerpont => ["6.33 lid 4"]
  | .noodsein => ["4.01 lid 4"]
  | .blijfWeg => ["4.04"]
  | _ => []

/-- Bevinding: bijlage 6 geeft hetzelfde patroon aan seinen met een andere betekenis. Twee korte
stoten betekenen "Ik ga bakboord uit" (afdeling A), "Ik wil stuurboord op stuurboord
voorbijvaren" (B), "Akkoord, u kunt mij aan bakboord voorbijlopen" en "Neen, u moet mij aan
bakboord voorbijlopen" (C). De betekenis volgt alleen uit de situatie. -/
theorem bijlage6_tweeKort :
    Geluidssein.ikGaBakboordUit.patroon = Geluidssein.ikWilStuurboordOpStuurboord.patroon ∧
      Geluidssein.ikGaBakboordUit.patroon = Geluidssein.neenUMoetAanBakboord.patroon := by decide

/-! ## Art. 4.01: algemene bepalingen -/

/-- Art. 4.01 lid 1: het middel waarmee de seinen (niet de klokslagen) worden gegeven. -/
@[artikel "4.01" 1]
inductive Seinmiddel where
  | mechanischeInstallatie
  | toeterOfHoorn
  | mond
  deriving DecidableEq, Repr

/-- Art. 4.01 lid 1: het middel is toegestaan. Een groot motorschip gebruikt een mechanische
installatie, hoog en vrij naar voren (en zo mogelijk naar achteren); een ander groot schip en een
klein motorschip een installatie of een geschikte toeter of hoorn. Voor andere kleine schepen
schrijft het artikel niets voor. -/
@[artikel "4.01" 1]
def art4_01_lid1_middelToegestaan (v : Vaartuig) (m : Seinmiddel) : Bool :=
  if art1_01_A3_grootSchip v && art1_01_A2_motorschip v then m == .mechanischeInstallatie
  else if art1_01_A3_grootSchip v || art1_01_A2_motorschip v then m != .mond
  else true

/-- Art. 4.01 lid 2: een groot motorschip toont tegelijk met een geluidssein (niet bij klokslagen)
een geel helder rondom lichtsein. Art. 10.06: een zeegaand motorschip hoeft dat niet. -/
@[artikel "4.01" 2]
def art4_01_lid2_geelLichtVereist (v : Vaartuig) (sein : List Stoot) : Bool :=
  art1_01_A3_grootSchip v && art1_01_A2_motorschip v && !art1_01_A7_zeegaand v &&
    !sein.all (· == .klokslagen)

/-- Art. 4.01 lid 3: in een samenstel geeft alleen het schip met de schipper van het samenstel
de seinen. -/
@[artikel "4.01" 3]
def art4_01_lid3_magSeinen (inSamenstel schipperVanSamenstelAanBoord : Bool) : Bool :=
  !inSamenstel || schipperVanSamenstelAanBoord

/-! ## Art. 4.02 en 4.03: welke seinen -/

/-- Art. 4.02 lid 2 en 3: de seinen die een klein schip mag geven. Verplicht zo nodig:
attentie, "Ik kan niet manoeuvreren" en het noodsein; toegestaan: de overige algemene seinen van
afdeling A en het mistsein van afdeling G. Verboden: de manoeuvreerseinen van B–E. -/
@[artikel "4.02"]
def art4_02_kleinMag (s : Geluidssein) : Bool :=
  match s.afdeling with
  | .A | .G => true
  | _ => false

/-- Art. 4.02 lid 2: de seinen die een klein schip ter voorkoming van aanvaring zo nodig moet
geven. -/
@[artikel "4.02" 2]
def art4_02_lid2_kleinMoet (s : Geluidssein) : Bool :=
  s == .attentie || s == .ikKanNietManoeuvreren || s == .noodsein

/-- Een klein schip mag niet aankondigen dat het een haven uitvaart of keert. -/
theorem art4_02_lid3 :
    art4_02_kleinMag .havenStuurboordUit = false ∧ art4_02_kleinMag .kerenOverBakboord = false ∧
      art4_02_kleinMag .ikGaStuurboordUit = true := by decide

/-- Art. 4.03: de installatie mag alleen voor de seinen van het reglement worden gebruikt, in de
voorziene omstandigheden, of voor berichten aan schepen of de wal als dat niet tot verwarring
kan leiden. -/
@[artikel "4.03"]
def art4_03_gebruikToegestaan (reglementairSein voorzieneOmstandigheid bericht verwarring :
    Bool) : Bool :=
  (reglementairSein && voorzieneOmstandigheid) || (bericht && !verwarring)

/-! ## Art. 4.04: blijf-weg-sein -/

/-- Art. 4.04 lid 1 en 3: wie het blijf-weg-sein moet geven. Tankschepen met de tekens van art.
3.14 lid 1 of 2 en schepen met de tekens van lid 3, bij een gebeurtenis waardoor de vervoerde
gevaarlijke stoffen kunnen vrijkomen; niet een duwbak of ander schip zonder bemanning (in een
samenstel geeft het schip van de schipper het sein). -/
@[artikel "4.04"]
def art4_04_moetSeinen (tankschip : Bool) (stof : GevaarlijkeStof) (dreigtVrijTeKomen
    bemand : Bool) : Bool :=
  dreigtVrijTeKomen && bemand &&
    match stof with
    | .ontplofbaar => true
    | _ => tankschip

/-- Art. 4.04 lid 2: het sein wordt ten minste 15 minuten ononderbroken herhaald, automatisch na
inschakelen, zonder dat het ongewild in werking kan treden. -/
@[artikel "4.04" 2]
def art4_04_lid2_nageleefd (minutenHerhaald : Nat) (automatisch nietOngewild : Bool) : Bool :=
  decide (15 ≤ minutenHerhaald) && automatisch && nietOngewild

/-- Bevinding: lid 1 eist voor de brandbare en schadelijke stoffen (art. 3.14 lid 1 en 2) een
tankschip, maar voor de ontplofbare stoffen (lid 3) niet. Een droge-ladingschip met twee blauwe
kegels hoeft geen blijf-weg-sein te geven als de lading dreigt vrij te komen. -/
theorem art4_04_drogeLading :
    art4_04_moetSeinen false .schadelijk true true = false ∧
      art4_04_moetSeinen false .ontplofbaar true true = true := ⟨rfl, rfl⟩

end Wetgeving.Binnenvaartpolitiereglement
