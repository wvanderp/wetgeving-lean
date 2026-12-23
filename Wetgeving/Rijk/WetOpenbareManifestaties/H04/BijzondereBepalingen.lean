import Basis.Verwijzing
/-! Wom paragraaf IV, bijzondere bepalingen. -/

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 9 leden 1 en 4: de gebouwen waarvoor de bijzondere bescherming geldt. -/
@[artikel "9"]
def art9_beschermdGebouw (ighOfDiplomatiekeOfConsulaireVertegenwoordiging
    volkenrechtelijkeOrganisatieMetOvereenkomstigeBeschermingsverplichting : Bool) : Bool :=
  ighOfDiplomatiekeOfConsulaireVertegenwoordiging ||
    volkenrechtelijkeOrganisatieMetOvereenkomstigeBeschermingsverplichting

/-- Wom art. 9 lid 1: gedragingen van houders of deelnemers die het functioneren van
een beschermde instelling aantasten, zijn in de nabijheid van haar gebouw verboden. -/
@[artikel "9" 1]
def art9_lid1_verboden (nabijBeschermdGebouw houdtOfNeemtDeel tastFunctionerenAan : Bool) : Bool :=
  nabijBeschermdGebouw && houdtOfNeemtDeel && tastFunctionerenAan

/-- Wom art. 9 lid 2: de burgemeester kan tijdens de manifestatie een aanwijzing geven
ter bestrijding van een gedraging als bedoeld in lid 1. -/
@[artikel "9" 2]
def art9_lid2_grondVoorAanwijzing (tijdensManifestatie bestrijdtGedragLid1 : Bool) : Bool :=
  tijdensManifestatie && bestrijdtGedragLid1

/-- Wom art. 9 lid 3: de burgemeester kan beëindiging en uiteengaan opdragen indien
een aanwijzing uit lid 2 wordt geschonden en de omstandigheden dit vorderen. -/
@[artikel "9" 3]
def art9_lid3_grondVoorBeëindiging (strijdMetAanwijzingLid2 omstandighedenVorderen : Bool) : Bool :=
  strijdMetAanwijzingLid2 && omstandighedenVorderen

/-- Wom art. 9 lid 5: de betrokken ministers maken de gebouwen uit lid 4 bekend in de
Nederlandse Staatscourant. -/
@[artikel "9" 5]
def art9_lid5_nageleefd (gebouwOnderLid4 bekendgemaaktDoorMinistersInStaatscourant : Bool) : Bool :=
  !gebouwOnderLid4 || bekendgemaaktDoorMinistersInStaatscourant

/-- Wom art. 10: klokgelui bij godsdienstige, levensbeschouwelijke of lijkplechtigheden,
en oproepen tot belijden, zijn toegestaan binnen toepasselijke regels over duur en geluidsniveau. -/
@[artikel "10"]
def art10_toegestaan (klokgeluiBijPlechtigheid oproepTotBelijden
    voldoetRegelsDuurEnGeluidsniveau : Bool) : Bool :=
  (klokgeluiBijPlechtigheid || oproepTotBelijden) && voldoetRegelsDuurEnGeluidsniveau

end Wetgeving.WetOpenbareManifestaties
