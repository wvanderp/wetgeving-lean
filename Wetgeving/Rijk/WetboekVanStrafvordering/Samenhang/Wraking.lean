import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Wraking
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Wraking

/-!
# Wraking in het strafrecht en in het bestuursrecht

Bron: BWBR0001903, art. 512–518, toestand van 1 juli 2026; BWBR0005537, art. 8:15–8:20, toestand van 17 december 2026.

Dezelfde wet (Stb. 2025, 333) gaf beide regelingen op 1 januari 2026 dezelfde twee regels: een gewraakte rechter onthoudt zich, en een kansloos verzoek kan
zonder zitting worden afgedaan.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Dezelfde behandeling, gezien door de Awb. Of de beslissing in het openbaar is uitgesproken, vraagt alleen de Awb. -/
def Wrakingsbehandeling.alsAwb (b : Wrakingsbehandeling) (openbaar : Bool) : Awb.Wisselbehandeling where
  meervoudigeKamer := b.kamerZonderHem
  betrokkenRechterDoetMee := !b.kamerZonderHem
  terZitting := b.terZitting
  gelegenheidGehoord := b.gelegenheidGehoord
  kennelijkZonderZitting := b.kennelijkZonderZitting
  openbaarUitgesproken := openbaar
  gemotiveerd := b.gemotiveerdEnMedegedeeld
  meegedeeld := b.gemotiveerdEnMedegedeeld

/-- **De strafrechter en de bestuursrechter behandelen een wraking gelijk, op één eis na**: de bestuursrechter spreekt de beslissing in het openbaar uit
(art. 8:18 lid 4 Awb), art. 515 lid 4 vraagt dat niet. -/
theorem wraking_alsAwb (b : Wrakingsbehandeling) (openbaar : Bool) :
    (b.alsAwb openbaar).inOrde .wraking = (b.inOrde && openbaar) := by
  rcases b with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases openbaar <;> rfl

/-- Een gewraakte rechter mag in beide stelsels intussen hetzelfde: alleen wat geen uitstel duldt. -/
theorem wraking_onthouden_alsAwb (duldtGeenUitstel : Bool) :
    art513_magHandelen duldtGeenUitstel = Awb.wisselverzoek_magHandelen .wraking duldtGeenUitstel := by cases duldtGeenUitstel <;> rfl

end Wetgeving.WetboekVanStrafvordering
