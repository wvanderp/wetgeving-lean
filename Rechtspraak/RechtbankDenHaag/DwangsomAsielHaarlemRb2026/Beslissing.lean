import Rechtspraak.HofVanJustitieEU.TorubarovHvJ2019.Maatstaf
import Rechtspraak.HofVanJustitieEU.WojewodaSlaskiHvJ2026.Maatstaf
import Rechtspraak.RaadVanState.AfwijkenVanAfdelingRvS2026.Maatstaf
import Rechtspraak.RechtbankDenHaag.DwangsomAsielHaarlemRb2026.Kader
import Wetgeving.Europa.Procedurerichtlijn.H05.Rechtsmiddel
import Wetgeving.Rijk.Grondwet.H05.Buitenland

/-!
# Rb. Den Haag, zittingsplaats Haarlem, 24 december 2026: geen dwangsom

Bron: [ECLI:NL:RBDHA:2026:38403](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBDHA:2026:38403), r.o. 4–8.
-/

namespace Rechtspraak.DwangsomAsielHaarlemRb2026

open Wetgeving WojewodaSlaskiHvJ2026 TorubarovHvJ2019

/-- Wat de rechtbank vaststelt. Of schadevergoeding achteraf voldoende is, laat zij uitdrukkelijk open (r.o. 6.4). -/
@[overweging "5.2", overweging "6.2", overweging "6.3", overweging "6.4", overweging "7.2", overweging "7.3",
  overweging "7.4", overweging "7.5"]
def vaststellingen : Vaststellingen where
  gewaarborgd := some true                       -- 5.1 en 5.2
  lezing := some .toegangEnTermijn               -- 6.2 en 6.3
  strijdDoeltreffendheid := some false           -- 7.2
  strijdGelijkwaardigheid := some false          -- 7.3
  strijdAndereBeginselen := some false           -- 7.4 en 7.5

/-- De beslissing: aan de opdracht wordt geen dwangsom verbonden (r.o. 9.2, 10.2 en 11). -/
@[overweging "9.2", overweging "10.2", overweging "11"]
def geenDwangsom (o : Oordelen) : Bool := !dwangsomNu o

/-- De motivering draagt de beslissing: zij volgt, wat er ook op het open punt had gestaan. -/
theorem geenDwangsom_gedragen : draagkracht vaststellingen.aanvullingen geenDwangsom = .draagt := by decide

/-- Hetzelfde voor elk oordeel dat bij de vaststellingen past. -/
theorem geenDwangsom_volgt (o : Oordelen) (h : vaststellingen.strookt o) : geenDwangsom o = true :=
  draagkracht_draagt geenDwangsom_gedragen o (vaststellingen.volledig o h)

/-! ## Welke stappen nodig zijn -/

/-- Alles rust op de lezing van "doeltreffend". Valt zij weg, dan is de motivering onvolledig. -/
theorem lezing_nodig :
    draagkracht { vaststellingen with lezing := none }.aanvullingen geenDwangsom = .onvolledig := by decide

/-- Ook de toets aan de beginselen van r.o. 7 is nodig, elk afzonderlijk. -/
theorem beginselen_nodig :
    draagkracht { vaststellingen with strijdDoeltreffendheid := none }.aanvullingen geenDwangsom = .onvolledig ∧
    draagkracht { vaststellingen with strijdGelijkwaardigheid := none }.aanvullingen geenDwangsom = .onvolledig ∧
    draagkracht { vaststellingen with strijdAndereBeginselen := none }.aanvullingen geenDwangsom = .onvolledig := by
  decide

/-- R.o. 5 is niet nodig voor de uitkomst: valt het recht op tijdig beslissen buiten het Unierecht, dan is er ook geen
dwangsom. -/
theorem rov5_nietNodig :
    draagkracht { vaststellingen with gewaarborgd := none }.aanvullingen geenDwangsom = .draagt := by decide

/-- R.o. 4.2: art. 46 lid 1 van de Procedurerichtlijn noemt het niet tijdig beslissen niet. Daarom moet het recht uit
art. 47 Handvest zelf komen. -/
@[overweging "4.2"]
theorem nietInArt46 : Procedurerichtlijn.art46_lid1_genoemd .nietTijdigBeslist = false := rfl

/-- R.o. 8: de rechter mag art. 71b Vw 2000 niet aan de Grondwet toetsen (art. 120 Grondwet). Dat zegt niets over de toets aan
het Unierecht: als die anders uitvalt, helpt art. 120 niet. -/
@[overweging "8"]
theorem grondwet_nietNogEens :
    Grondwet.art94_120_magToetsen .wet .aanGrondwet = false ∧
    dwangsomNu ⟨true, .middelTotNaleving, false, false, false, false⟩ = true := by decide

/-! ## Draagt punt 35 van Wojewoda Śląski de lezing van r.o. 6.2?

R.o. 6.2 leidt haar regel af uit de tweede zin van punt 35 ("volgt namelijk"). De lezing van art. 47 volgt daar alleen uit als
die zin ook geldt zonder dat overmacht is vastgesteld. -/

/-- De lezing van art. 47 die volgt uit punt 35: is de rechter nooit verplicht een sanctie op te leggen, dan volstaan toegang
en een nieuwe termijn. Zwijgt het punt, dan blijft de lezing open. Dit gaat nog mee met de stap van de rechtbank dat een
"sanctie … wegens het niet naleven van die termijn" hetzelfde is als een dwangmiddel om een vonnis te doen naleven. -/
@[overweging "6.2"]
def lezingUitPunt35 (l : Lezing35) (overmachtVastgesteld : Bool) : Option Lezing :=
  if punt35_geenSanctieplicht l overmachtVastgesteld = some true then some .toegangEnTermijn else none

/-- De rechtbank stelt geen overmacht vast. Leest zij punt 35 als algemene regel, dan draagt het haar lezing. Gelezen zoals
het er staat ("Indien dit het geval is") zwijgt het punt, en is de motivering zonder andere grond onvolledig. -/
@[overweging "6.2"]
theorem punt35_beslist :
    draagkracht { vaststellingen with lezing := lezingUitPunt35 .altijd false }.aanvullingen geenDwangsom = .draagt ∧
    draagkracht { vaststellingen with lezing := lezingUitPunt35 .bijOvermacht false }.aanvullingen geenDwangsom
      = .onvolledig := by decide

/-- Was er wel overmacht vastgesteld, dan had de letterlijke lezing volstaan. -/
theorem punt35_metOvermacht (l : Lezing35) : lezingUitPunt35 l true = some .toegangEnTermijn := by
  cases l <;> rfl

/-! ## Torubarov en de Afdeling -/

/-- R.o. 6.2.1: de rechtbank beperkt Torubarov tot een uitspraak met een inhoudelijk oordeel over bescherming. Dan verbiedt
het arrest de afschaffing niet. Het zegt ook niet dat zij mag. Het onderscheid neemt dus een bezwaar weg, maar levert zelf
geen grond voor de lezing van r.o. 6.2. -/
@[overweging "6.2.1"]
theorem torubarov_zwijgt : strijdMetArt47 .naInhoudelijkOordeel false false = none := rfl

/-- In de lezing van de Afdeling en Amsterdam is er wel strijd. -/
theorem torubarov_andereLezing : strijdMetArt47 .elkeUitspraak false false = some true := rfl

/-- R.o. 6.2.2: de rechtbank wijkt af van de Afdeling. Haar redenen zijn een nieuw arrest en een andere lezing van Torubarov.
Aan de eis dat zij de afwijking motiveert, is voldaan. Dat zegt niet dat de motivering overtuigt. -/
@[overweging "6.2.2"]
theorem afwijking_toegestaan : AfwijkenVanAfdelingRvS2026.magAfwijken [.anders, .anders] = true := rfl

end Rechtspraak.DwangsomAsielHaarlemRb2026
