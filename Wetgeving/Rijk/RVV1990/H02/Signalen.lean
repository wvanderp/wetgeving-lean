import Basis.Verwijzing
import Wetgeving.Rijk.RVV1990.H01.Begrippen

/-!
# RVV 1990, hoofdstuk II, § 12: signalen (art. 29)

Bron: BWBR0004825, toestand 1 juli 2023 (`BWBR0004825_2023-07-01_0.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0004825/2024-02-09>

APV 5:33 lid 3 onder a zondert het gebruik uit "ten dienste van politie, brandweer en
geneeskundige hulpverlening en van andere krachtens artikel 29, eerste lid, [RVV 1990] door de
bevoegde minister aangewezen hulpverleningsdiensten". Welke diensten de minister heeft
aangewezen, staat in de Regeling optische en geluidssignalen 2009; hier is dat een invoergegeven.
-/

namespace Wetgeving.RVV1990

/-- De diensten die art. 29 lid 1 noemt. -/
@[artikel "29"]
inductive Art29_Dienst where
  | politie
  | brandweer
  /-- Diensten voor spoedeisende medische hulpverlening (art. 1: de Regionale
  Ambulancevoorzieningen en diensten in hun opdracht). -/
  | spoedeisendeMedischeHulpverlening
  /-- Een andere hulpverleningsdienst; `aangewezen`: door Onze Minister aangewezen. -/
  | andereHulpverleningsdienst (aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 29 lid 1: bestuurders van motorvoertuigen in gebruik bij deze diensten voeren blauw
zwaai-, flits- of knipperlicht en een tweetonige hoorn om kenbaar te maken dat zij een dringende
taak vervullen. Geeft de dienst die bevoegdheid? -/
@[artikel "29" 1]
def art29_lid1_dienst : Art29_Dienst → Bool
  | .andereHulpverleningsdienst aangewezen => aangewezen
  | _ => true

/-- Art. 29 lid 1: het voertuig moet een motorvoertuig zijn (art. 1), in gebruik bij een dienst
uit lid 1, dat een dringende taak vervult. -/
@[artikel "29" 1]
def art29_lid1_magSignalenVoeren (v : Voertuig) (d : Art29_Dienst) (dringendeTaak : Bool) : Bool :=
  art1_motorvoertuig v && art29_lid1_dienst d && dringendeTaak

/-- Een niet aangewezen hulpverleningsdienst (bijv. een particuliere beveiliger) valt buiten
art. 29 lid 1. -/
example : art29_lid1_dienst (.andereHulpverleningsdienst false) = false := rfl

end Wetgeving.RVV1990
