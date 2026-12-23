import Wetgeving.Rijk.Omgevingsbesluit.H02.GemeentelijkeRegels

/-!
# Welke APV-vergunningen omgevingsvergunningen zijn

Art. 2.1a Omgevingsbesluit met art. 22.8 Omgevingswet, toegepast op de vergunningen van de APV.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving.Omgevingsbesluit

/-- De APV-vergunningen: kappen (4:11) en een uitweg (2:12) zijn omgevingsvergunningen; een weg
aanleggen (2:11) alleen als ook het ruimtelijk plan een vergunning eist. Een evenement of terras
is het niet. -/
theorem art2_1a_apv :
    art2_1a_isOmgevingsvergunning .houtopstandVellen = true ∧
    art2_1a_isOmgevingsvergunning .uitweg = true ∧
    art2_1a_isOmgevingsvergunning (.wegAanleggenOfVeranderen true) = true ∧
    art2_1a_isOmgevingsvergunning (.wegAanleggenOfVeranderen false) = false ∧
    art2_1a_isOmgevingsvergunning .anders = false := by decide

end Wetgeving.APVNissewaard2020.Samenloop
