import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Curatele
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht

/-!
# Burgerlijk Wetboek Boek 3, art. 3:32: wie bekwaam is

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

"Voor zover de wet niet anders bepaalt" verwijst vooral naar Boek 1: minderjarigen (art. 1:234) en mensen onder curatele (art. 1:381). Voor een arbeidsovereenkomst (art. 7:612) en een testament (art. 4:55) gelden eigen regels. Een geestelijke stoornis maakt niet onbekwaam; daarvoor is art. 3:34.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De staat van wie handelt. Bewind en mentorschap beperken wat iemand over bepaalde goederen of zorg kan beslissen, maar maken hem niet onbekwaam in de zin van art. 3:32. -/
@[artikel "3:32" 1]
inductive Handelende where
  | meerderjarig
  /-- Met de gegevens van art. 1:234 en 1:235. -/
  | minderjarig (toestemming : Vertegenwoordigerstoestemming) (gebruikelijk : Bool) (handlichting : List Handelingssoort)
  /-- Met de gegevens van art. 1:381. -/
  | onderCuratele (grond : Art1_378_Grond) (handeling : Curandushandeling) (toestemming : Curatortoestemming)
  deriving DecidableEq, Repr

/-- Dezelfde handeling, gelezen met haar soort. Wie over een registergoed, effect of hypothecaire vordering beschikt zonder dat bij de curatele te noemen, doet geen "gewone" handeling: de curator heeft er een machtiging voor nodig (art. 1:386 lid 1 met 1:345 lid 1 onder a). Noemt de handeling zelf al wat zij is, zoals een beheersdaad, dan geldt dat. Onderdeel a geldt voor elk goed: wie een schilderij of auto verkoopt, vult daarom `.beschikken` in, want `.overig` bij de soort `.overig` is een gewone handeling zoals een koop. Leeskeuze: een gebruikelijke, niet bovenmatige gift van effecten valt alleen onder b en is vrij. -/
@[artikel "1:381" 3, artikel "1:386" 1]
def Curandushandeling.voorSoort : Curandushandeling → Handelingssoort → Curandushandeling
  | .gewoon .overig gemachtigd, .registergoedEffectOfHypothecaireVordering => .gewoon (.beschikken none) gemachtigd
  | h, _ => h

/-- Art. 3:32 lid 1: iedere natuurlijke persoon is bekwaam, "voor zover de wet niet anders bepaalt". Dat doet Boek 1. `wetAnders`: wat een bijzondere bepaling over deze handeling zegt, in beide richtingen, zoals art. 7:612 (`art7_612_bekwaam`) of
art. 4:55 (`Testeerder.kan`); zij gaat voor. -/
@[artikel "3:32" 1]
def Handelende.bekwaam (h : Handelende) (soort : Handelingssoort) (wetAnders : Option Bool := none) : Bool := wetAnders.getD <| match h with
  | .meerderjarig => true
  | .minderjarig t g hl => art1_234_bekwaam soort t g hl
  | .onderCuratele g c t => (c.voorSoort soort).bekwaam g t

/-- Art. 3:32 lid 2: het gebrek dat de onbekwaamheid geeft, om in `Rechtshandeling.gebreken` te zetten. -/
@[artikel "3:32" 1, artikel "3:32" 2]
def Handelende.gebreken (h : Handelende) (soort : Handelingssoort) (wetAnders : Option Bool := none) : List Gebrek := if h.bekwaam soort wetAnders then [] else [.onbekwaamheid]

/-- **Een kind koopt geldig een ijsje, en zonder toestemming geen scooter.** De scooterkoop is niet nietig maar vernietigbaar: de ouders kunnen haar ook laten bestaan. -/
theorem art3_32_scooter :
    Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := (Handelende.minderjarig .geen true []).gebreken .overig } = .geldig ∧
      Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := (Handelende.minderjarig .geen false []).gebreken .overig } = .vernietigbaar := by decide

/-- Art. 7:612 lid 1, eerste zin: vanaf zestien jaar is een minderjarige bekwaam om een arbeidsovereenkomst aan te gaan. `none`: jonger of al meerderjarig (art. 1:233), dan zegt deze zin niets en geldt Boek 1. -/
@[artikel "7:612" 1]
def art7_612_bekwaam (geboren op : Datum) (meerderjarigVerklaard : Bool := false) : Option Bool :=
  if art1_233_minderjarig geboren op meerderjarigVerklaard && geboren.leeftijdBereikt op 16 then some true else none

/-- **Een zestienjarige kan zonder zijn ouders een baan aannemen, maar geen scooter kopen.** Een dag voor zijn zestiende verjaardag is ook de arbeidsovereenkomst nog vernietigbaar, tenzij de ouders toestemming gaven. -/
theorem art3_32_bijbaan : let kind : Handelende := .minderjarig .geen false []; let baan (op : Datum) := art7_612_bekwaam ⟨2010, 6, 1⟩ op
    Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := kind.gebreken .overig (baan ⟨2026, 6, 1⟩) } = .geldig ∧ Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := kind.gebreken .overig (baan ⟨2026, 5, 31⟩) } = .vernietigbaar ∧
    (Handelende.minderjarig .bepaald false []).bekwaam .overig (baan ⟨2026, 5, 31⟩) = true ∧ kind.bekwaam .overig = false := by decide +kernel

/-- **Wie op zijn veertigste onder curatele staat, kan niet alleen een baan aannemen**: art. 7:612 helpt alleen minderjarigen, dus de arbeidsovereenkomst is vernietigbaar. De regel stopt op de achttiende verjaardag of bij een
meerderjarigverklaring; daarna beslist Boek 1. -/
theorem art7_612_curatele : let curandus : Handelende := .onderCuratele .toestand .gewoon .geen; let geboren : Datum := ⟨1986, 6, 1⟩
    Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := curandus.gebreken .overig (art7_612_bekwaam geboren ⟨2026, 6, 1⟩) } = .vernietigbaar ∧
    art7_612_bekwaam geboren ⟨2004, 5, 31⟩ = some true ∧ art7_612_bekwaam geboren ⟨2004, 6, 1⟩ = none ∧ art7_612_bekwaam geboren ⟨2003, 6, 1⟩ true = none := by decide +kernel

/-- **Wie meerderjarig is, is bekwaam, en een andere wet kan dat ook wegnemen**: een bijzondere bepaling gaat in beide richtingen voor Boek 1. -/
theorem art3_32_wetAnders (h : Handelende) (s : Handelingssoort) (b : Bool) : Handelende.meerderjarig.bekwaam s = true ∧ h.bekwaam s (some b) = b ∧ (Handelende.onderCuratele .toestand .gewoon .geen).bekwaam s = false :=
  ⟨rfl, rfl, by cases s <;> decide⟩

/-- **Wie onder curatele staat, koopt met het ja van zijn curator een fiets, maar verkoopt zo niet zijn huis of een schilderij**: daarvoor moet de kantonrechter de curator hebben gemachtigd, of moet het een gewone beheersdaad zijn of op bevel van de rechter gebeuren. Een kind met toestemming van zijn ouder is wel bekwaam; daar staat de machtiging los van (art. 1:345 en 1:347). -/
theorem art3_32_curateleHuis (g : Art1_378_Grond) : let huis : Handelingssoort := .registergoedEffectOfHypothecaireVordering; let ja : Curatortoestemming := .handeling true
    (Handelende.onderCuratele g .gewoon ja).bekwaam .overig = true ∧ (Handelende.onderCuratele g .gewoon ja).bekwaam huis = false ∧ (Handelende.onderCuratele g (.gewoon .overig true) ja).bekwaam huis = true ∧ (Handelende.onderCuratele g (.gewoon (.beschikken none)) ja).bekwaam .overig = false ∧
    (Handelende.onderCuratele g (.gewoon .overig true) .geen).bekwaam huis = false ∧ (Handelende.onderCuratele g (.gewoon (.beschikken (some .gewoneBeheersdaad))) ja).bekwaam huis = true ∧
    (Handelende.onderCuratele g .procederenOverCuratele .geen).bekwaam huis = true ∧ (Handelende.minderjarig .bepaald false []).bekwaam huis = true := by cases g <;> decide

/-- **Een volmacht maakt van een kind geen volwassene, en neemt ook geen toestemming weg** (art. 3:63 lid 2): wat de gevolmachtigde doet, is even geldig als wanneer het kind het zelf had gedaan. Met toestemming van de ouders is de koop dus geldig, zonder is hij vernietigbaar, hoe volwassen de gevolmachtigde ook is. -/
theorem art3_63_alsofZelf (h : Handelende) (s : Handelingssoort) (z : Zijdigheid) : art3_63_lid2_geldigheid (h.bekwaam s) z = Rechtshandeling.geldigheid { zijdigheid := z, gebreken := h.gebreken s } ∧
    art3_63_lid2_geldigheid ((Handelende.minderjarig .bepaald false []).bekwaam .overig) .meerzijdig = .geldig ∧ art3_63_lid2_geldigheid ((Handelende.minderjarig .geen false []).bekwaam .overig) .meerzijdig = .vernietigbaar := by
  refine ⟨?_, by decide, by decide⟩
  simp only [art3_63_lid2_geldigheid, Handelende.gebreken]
  cases h.bekwaam s <;> cases z <;> rfl

end Wetgeving.BurgerlijkWetboek
